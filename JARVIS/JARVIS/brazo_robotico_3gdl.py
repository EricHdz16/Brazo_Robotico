import os
import sys
import csv
import json
import math
import shutil
import socket
import subprocess
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import numpy as np

# Soporte automático para PyQt5 o PyQt6
try:
    from PyQt5 import uic
    from PyQt5.QtWidgets import (
        QApplication, QMainWindow, QTableWidgetItem,
        QHeaderView, QMessageBox, QFileDialog
    )
    from PyQt5.QtCore import Qt, QTimer, pyqtSignal
except ImportError:
    from PyQt6 import uic
    from PyQt6.QtWidgets import (
        QApplication, QMainWindow, QTableWidgetItem,
        QHeaderView, QMessageBox, QFileDialog
    )
    from PyQt6.QtCore import Qt, QTimer, pyqtSignal

# Soporte para Arduino con pyFirmata2 (si no está instalado, corre en simulación)
try:
    from pyfirmata2 import Arduino
    FIRMATA_OK = True
except ImportError:
    FIRMATA_OK = False


class VentanaRobot(QMainWindow):
    senal_comando_remoto = pyqtSignal(dict)

    def __init__(self):
        super().__init__()

        # Cargar interfaz diseñada en Qt Designer
        carpeta_actual = os.path.dirname(os.path.abspath(__file__))
        ruta_ui = os.path.join(carpeta_actual, "base.ui")
        uic.loadUi(ruta_ui, self)

        # Parámetros geométricos D-H del brazo (mm)
        self.d_base = 40.0
        self.d1 = 36.0 + self.d_base  # 76 mm
        self.a1 = 15.0
        self.a2 = 120.0
        self.a3 = 90.0

        # Variables de Arduino (pines PWM D9, D10, D11)
        self.board = None
        self.s1_pin = None  # D9  - Base (J1)
        self.s2_pin = None  # D10 - Hombro (J2)
        self.s3_pin = None  # D11 - Codo (J3)

        # Variables del Visor 3D y Servidor para APK (puerto 8765)
        self.ruta_visor_3d = os.path.join(carpeta_actual, "visor_3d.html")
        self.ruta_control_movil = self._buscar_control_movil(carpeta_actual)
        self.puerto_servidor = 8765
        self.servidor_3d = None
        self.url_visor_3d = None

        # Estado de posición actual y lista de secuencia (Teach & Playback)
        self.pos_actual_hw = [90.0, 90.0, 90.0]
        self.secuencia = []
        self.reproduciendo = False
        self.paso_idx = 0
        self.ciclo_actual = 1
        self.inicio_paso = [90.0, 90.0, 90.0]
        self.objetivo_paso = [90.0, 90.0, 90.0]
        self.dist_max_paso = 0.0
        self.progreso_paso = 0.0
        self.ultima_matriz = [[1, 0, 0, 15.0], [0, 1, 0, 0.0], [0, 0, 1, 286.0], [0, 0, 0, 1.0]]
        self.ultimo_tcp = (15.0, 0.0, 286.0)
        self.estado_remoto = {}

        # Compatibilidad de enums entre PyQt5 y PyQt6
        self.align_center = getattr(Qt, "AlignmentFlag", Qt).AlignCenter
        stretch_mode = getattr(QHeaderView, "ResizeMode", QHeaderView).Stretch

        # Configurar tabla 4x4 de matriz D-H
        self.tabla_matriz.setRowCount(4)
        self.tabla_matriz.setColumnCount(4)
        self.tabla_matriz.horizontalHeader().setSectionResizeMode(stretch_mode)
        self.tabla_matriz.verticalHeader().setSectionResizeMode(stretch_mode)

        # Señal segura entre hilo HTTP (APK) y ventana Qt
        self.senal_comando_remoto.connect(self._procesar_comando_remoto)

        # Timers (evitan congelar la ventana y no saturan el puerto USB)
        self.timer_vivo = QTimer(self)
        self.timer_vivo.setSingleShot(True)
        self.timer_vivo.timeout.connect(self.enviar_actual_arduino)

        self.timer_play = QTimer(self)
        self.timer_play.setInterval(20)  # 50 Hz para movimiento fluido
        self.timer_play.timeout.connect(self.tick_reproduccion)

        self.timer_espera = QTimer(self)
        self.timer_espera.setSingleShot(True)
        self.timer_espera.timeout.connect(self.avanzar_siguiente_paso)

        # Conectar Dials y SpinBoxes sincronizados
        self.dial_base.valueChanged.connect(lambda v: self.sincronizar_eje(self.spin_base, v))
        self.spin_base.valueChanged.connect(lambda v: self.sincronizar_eje(self.dial_base, v))

        self.dial_hombro.valueChanged.connect(lambda v: self.sincronizar_eje(self.spin_hombro, v))
        self.spin_hombro.valueChanged.connect(lambda v: self.sincronizar_eje(self.dial_hombro, v))

        self.dial_codo.valueChanged.connect(lambda v: self.sincronizar_eje(self.spin_codo, v))
        self.spin_codo.valueChanged.connect(lambda v: self.sincronizar_eje(self.dial_codo, v))

        # Conectar controles de modo en vivo, 3D y secuencia
        self.chk_tiempo_real.toggled.connect(self.al_cambiar_tiempo_real)
        self.btn_guardar_paso.clicked.connect(self.guardar_paso_actual)
        self.btn_home.clicked.connect(self.ir_a_home)
        self.btn_visor_3d.clicked.connect(self.abrir_visor_3d)

        self.btn_borrar_paso.clicked.connect(self.borrar_paso_seleccionado)
        self.btn_limpiar_lista.clicked.connect(self.limpiar_secuencia)
        self.btn_agregar_home.clicked.connect(self.agregar_paso_home)
        self.lista_pasos.itemDoubleClicked.connect(self.ir_a_paso_doble_clic)

        self.spin_delay.valueChanged.connect(lambda _: self.actualizar_estado_remoto())
        self.slider_velocidad.valueChanged.connect(self._al_cambiar_velocidad)
        self.spin_ciclos.valueChanged.connect(lambda _: self.actualizar_estado_remoto())
        self.chk_bucle.toggled.connect(self._al_cambiar_bucle)

        self.btn_play.clicked.connect(self.iniciar_secuencia)
        self.btn_stop.clicked.connect(lambda: self.detener_secuencia(manual=True))
        self.btn_guardar_csv.clicked.connect(self.guardar_rutina_csv)
        self.btn_cargar_csv.clicked.connect(self.cargar_rutina_csv)

        self.btn_stop.setEnabled(False)

        # Arranque inicial
        self.consola.append("=== BRAZO ROBÓTICO 3 GDL - JOINTS, PLAYBACK, 3D Y APK ===")
        self.consola.append(f"D-H: d1={self.d1}mm, a1={self.a1}mm, a2={self.a2}mm, a3={self.a3}mm")
        self.conectar_arduino_auto()
        self.ir_a_home()
        self.iniciar_servidor_3d()
        self.intentar_adb_reverse()

    def _buscar_control_movil(self, carpeta_actual):
        candidatos = [
            os.path.join(carpeta_actual, "index.html"),
            os.path.join(carpeta_actual, "control_movil", "www", "index.html"),
            os.path.abspath(os.path.join(carpeta_actual, "..", "control_movil", "www", "index.html")),
            os.path.abspath(os.path.join(carpeta_actual, "..", "..", "control_movil", "www", "index.html")),
        ]
        for ruta in candidatos:
            if os.path.exists(ruta):
                return ruta
        return candidatos[-1]

    def _al_cambiar_velocidad(self, v):
        self.lbl_vel_val.setText(f"{v} / 10")
        self.actualizar_estado_remoto()

    def _al_cambiar_bucle(self, activo):
        self.spin_ciclos.setEnabled(not activo)
        self.actualizar_estado_remoto()

    # ==================== CONEXIÓN ARDUINO ====================
    def conectar_arduino_auto(self):
        if not FIRMATA_OK:
            self.consola.append("[SIMULACIÓN] pyFirmata2 no instalado. Trabajando en modo virtual.")
            return
        try:
            self.board = Arduino(Arduino.AUTODETECT)
            self.s1_pin = self.board.get_pin("d:9:s")
            self.s2_pin = self.board.get_pin("d:10:s")
            self.s3_pin = self.board.get_pin("d:11:s")
            self.consola.append(f"[OK] Arduino conectado en {self.board.name} (D9, D10, D11).")
        except Exception:
            self.board = None
            self.consola.append("[SIMULACIÓN] Arduino no detectado por USB. Modo virtual activo.")

    def escribir_servos(self, s1, s2, s3):
        a1 = int(round(max(0.0, min(180.0, s1))))
        a2 = int(round(max(0.0, min(180.0, s2))))
        a3 = int(round(max(0.0, min(180.0, s3))))
        self.pos_actual_hw = [float(a1), float(a2), float(a3)]

        if self.board and self.s1_pin and self.s2_pin and self.s3_pin:
            try:
                self.s1_pin.write(a1)
                self.s2_pin.write(a2)
                self.s3_pin.write(a3)
            except Exception as e:
                self.consola.append(f"[ERROR USB] Se perdió conexión: {e}")
                self.board = None

    # ==================== CINEMÁTICA DIRECTA (D-H) ====================
    def servo_a_theta(self, angulo_servo):
        return float(angulo_servo) - 90.0

    def matriz_dh(self, th_deg, d, a, al_deg):
        th = math.radians(th_deg)
        al = math.radians(al_deg)
        ct, st = math.cos(th), math.sin(th)
        ca, sa = math.cos(al), math.sin(al)
        return np.array([
            [ct, -st * ca,  st * sa, a * ct],
            [st,  ct * ca, -ct * sa, a * st],
            [0.0,      sa,       ca,      d],
            [0.0,     0.0,      0.0,    1.0]
        ], dtype=float)

    def calcular_cinematica_directa(self, t1_deg, t2_deg, t3_deg):
        t1 = math.radians(t1_deg)
        t2 = math.radians(t2_deg)
        t3 = math.radians(t3_deg)

        s1, c1 = math.sin(t1), math.cos(t1)
        s2, c2 = math.sin(t2), math.cos(t2)
        s3, c3 = math.sin(t3), math.cos(t3)

        r_brazo = (90.0 * s2 * c3) + (90.0 * c2 * s3) + (120.0 * s2)
        x = c1 * r_brazo + 15.0 * c1
        y = s1 * r_brazo + 15.0 * s1
        z = (90.0 * c2 * c3) - (90.0 * s2 * s3) + (120.0 * c2) + self.d1

        A1 = self.matriz_dh(t1_deg, self.d1, self.a1, -90.0)
        A2 = self.matriz_dh(t2_deg - 90.0, 0.0, self.a2, 0.0)
        A3 = self.matriz_dh(t3_deg, 0.0, self.a3, 0.0)
        T03 = A1 @ A2 @ A3

        return x, y, z, T03

    # ==================== ESTADO COMPARTIDO (3D + APK) ====================
    def actualizar_estado_remoto(self):
        s1 = self.dial_base.value()
        s2 = self.dial_hombro.value()
        s3 = self.dial_codo.value()
        t1 = self.servo_a_theta(s1)
        t2 = self.servo_a_theta(s2)
        t3 = self.servo_a_theta(s3)
        x, y, z = self.ultimo_tcp

        self.estado_remoto = {
            "s1": s1,
            "s2": s2,
            "s3": s3,
            "theta1": round(t1, 1),
            "theta2": round(t2, 1),
            "theta3": round(t3, 1),
            "x": round(x, 1),
            "y": round(y, 1),
            "z": round(z, 1),
            "matriz": self.ultima_matriz,
            "arduino_conectado": self.board is not None,
            "puerto_arduino": getattr(self.board, "name", None) if self.board else None,
            "secuencia": [dict(p) for p in self.secuencia],
            "reproduciendo": self.reproduciendo,
            "paso_idx": self.paso_idx,
            "ciclo_actual": self.ciclo_actual,
            "delay": round(self.spin_delay.value(), 1),
            "velocidad": self.slider_velocidad.value(),
            "ciclos": self.spin_ciclos.value(),
            "bucle": self.chk_bucle.isChecked(),
            "tiempo_real": self.chk_tiempo_real.isChecked(),
        }

    # ==================== CONTROL MANUAL EN TIEMPO REAL ====================
    def sincronizar_eje(self, widget_pareja, valor):
        widget_pareja.blockSignals(True)
        widget_pareja.setValue(valor)
        widget_pareja.blockSignals(False)

        self.actualizar_interfaz()

        if self.chk_tiempo_real.isChecked() and not self.reproduciendo:
            if not self.timer_vivo.isActive():
                self.timer_vivo.start(30)

    def al_cambiar_tiempo_real(self, activo):
        if activo and not self.reproduciendo:
            self.consola.append("[LIVE] Control en tiempo real ACTIVADO.")
            self.enviar_actual_arduino()
        elif not activo:
            self.consola.append("[LIVE] Control en tiempo real PAUSADO.")
        self.actualizar_estado_remoto()

    def actualizar_controles_ui(self, s1, s2, s3):
        widgets = [
            (self.dial_base, s1), (self.spin_base, s1),
            (self.dial_hombro, s2), (self.spin_hombro, s2),
            (self.dial_codo, s3), (self.spin_codo, s3),
        ]
        for w, val in widgets:
            w.blockSignals(True)
            w.setValue(int(round(val)))
            w.blockSignals(False)
        self.actualizar_interfaz()

    def actualizar_interfaz(self):
        s1 = self.dial_base.value()
        s2 = self.dial_hombro.value()
        s3 = self.dial_codo.value()

        t1 = self.servo_a_theta(s1)
        t2 = self.servo_a_theta(s2)
        t3 = self.servo_a_theta(s3)

        self.lbl_base.setText(f"Base (J1): {s1}°")
        self.lbl_hombro.setText(f"Hombro (J2): {s2}°")
        self.lbl_codo.setText(f"Codo (J3): {s3}°")

        x, y, z, T03 = self.calcular_cinematica_directa(t1, t2, t3)
        self.ultimo_tcp = (x, y, z)
        aviso = "  [¡Z < 0!]" if z < 0 else ""
        self.lbl_tcp.setText(f"TCP: X = {x:.1f} mm | Y = {y:.1f} mm | Z = {z:.1f} mm{aviso}")

        matriz_limpia = []
        for r in range(4):
            fila_m = []
            for c in range(4):
                val = float(T03[r, c])
                if abs(val) < 1e-4:
                    val = 0.0
                fila_m.append(round(val, 2 if c == 3 else 3))
                texto = f"{val:.2f}" if c == 3 else f"{val:.3f}"
                item = QTableWidgetItem(texto)
                item.setTextAlignment(self.align_center)
                self.tabla_matriz.setItem(r, c, item)
            matriz_limpia.append(fila_m)

        self.ultima_matriz = matriz_limpia
        self.actualizar_estado_remoto()
        return s1, s2, s3, x, y, z

    def enviar_actual_arduino(self):
        s1 = self.dial_base.value()
        s2 = self.dial_hombro.value()
        s3 = self.dial_codo.value()
        self.escribir_servos(s1, s2, s3)

    def ir_a_home(self):
        if self.reproduciendo:
            self.detener_secuencia(manual=True)
        self.actualizar_controles_ui(90, 90, 90)
        self.escribir_servos(90, 90, 90)
        self.consola.append(">> HOME: Servos en (90°, 90°, 90°).")

    # ==================== SECUENCIA (TEACH / GRABAR PASOS) ====================
    def refrescar_lista_pasos(self):
        self.lista_pasos.clear()
        for i, p in enumerate(self.secuencia, start=1):
            etiqueta = f"Paso {i:02d} | Base:{p['J1']:3d}°  Hombro:{p['J2']:3d}°  Codo:{p['J3']:3d}°"
            if p["J1"] == 90 and p["J2"] == 90 and p["J3"] == 90:
                etiqueta += "  [HOME]"
            self.lista_pasos.addItem(etiqueta)
        self.actualizar_estado_remoto()

    def guardar_paso_actual(self):
        s1 = self.dial_base.value()
        s2 = self.dial_hombro.value()
        s3 = self.dial_codo.value()
        self.secuencia.append({"J1": s1, "J2": s2, "J3": s3})
        self.refrescar_lista_pasos()
        self.lista_pasos.setCurrentRow(len(self.secuencia) - 1)
        self.consola.append(f"[+ PASO {len(self.secuencia):02d}] Grabado: J1={s1}°, J2={s2}°, J3={s3}°")

    def agregar_paso_home(self):
        self.secuencia.append({"J1": 90, "J2": 90, "J3": 90})
        self.refrescar_lista_pasos()
        self.lista_pasos.setCurrentRow(len(self.secuencia) - 1)
        self.consola.append(f"[+ PASO {len(self.secuencia):02d}] Grabado: HOME (90°, 90°, 90°)")

    def borrar_paso_por_indice(self, fila):
        if self.reproduciendo:
            return
        if fila < 0 or fila >= len(self.secuencia):
            self.consola.append("[AVISO] Selecciona un paso válido para borrarlo.")
            return
        self.secuencia.pop(fila)
        self.refrescar_lista_pasos()
        self.consola.append(f"[BORRADO] Se eliminó el paso {fila + 1:02d}.")

    def borrar_paso_seleccionado(self):
        self.borrar_paso_por_indice(self.lista_pasos.currentRow())

    def limpiar_secuencia(self):
        if self.reproduciendo:
            self.detener_secuencia(manual=True)
        self.secuencia.clear()
        self.refrescar_lista_pasos()
        self.consola.append("[LIMPIO] Lista de secuencia vaciada.")

    def ir_a_paso_indice(self, fila):
        if self.reproduciendo:
            return
        if 0 <= fila < len(self.secuencia):
            p = self.secuencia[fila]
            self.lista_pasos.setCurrentRow(fila)
            self.actualizar_controles_ui(p["J1"], p["J2"], p["J3"])
            self.escribir_servos(p["J1"], p["J2"], p["J3"])
            self.consola.append(f">> Vista previa Paso {fila + 1:02d}: ({p['J1']}°, {p['J2']}°, {p['J3']}°)")

    def ir_a_paso_doble_clic(self):
        self.ir_a_paso_indice(self.lista_pasos.currentRow())

    # ==================== REPRODUCCIÓN (PLAYBACK SUAVE + DELAY) ====================
    def bloquear_edicion_manual(self, bloquear):
        for w in [
            self.dial_base, self.spin_base,
            self.dial_hombro, self.spin_hombro,
            self.dial_codo, self.spin_codo,
            self.btn_guardar_paso, self.btn_borrar_paso,
            self.btn_limpiar_lista, self.btn_agregar_home,
            self.btn_guardar_csv, self.btn_cargar_csv
        ]:
            w.setEnabled(not bloquear)
        self.btn_play.setEnabled(not bloquear)
        self.btn_stop.setEnabled(bloquear)

    def iniciar_secuencia(self):
        if not self.secuencia:
            self.consola.append("[AVISO] No hay pasos guardados. Graba al menos 1 paso primero.")
            return
        if self.reproduciendo:
            return

        self.reproduciendo = True
        self.paso_idx = 0
        self.ciclo_actual = 1
        self.bloquear_edicion_manual(True)

        modo = "BUCLE INFINITO" if self.chk_bucle.isChecked() else f"{self.spin_ciclos.value()} ciclo(s)"
        self.consola.append(f"=== PLAY INICIADO ({len(self.secuencia)} pasos | {modo}) ===")
        self.preparar_paso_actual()

    def preparar_paso_actual(self):
        if not self.reproduciendo:
            return

        p = self.secuencia[self.paso_idx]
        self.lista_pasos.setCurrentRow(self.paso_idx)

        self.inicio_paso = list(self.pos_actual_hw)
        self.objetivo_paso = [float(p["J1"]), float(p["J2"]), float(p["J3"])]
        self.dist_max_paso = max(
            abs(self.objetivo_paso[i] - self.inicio_paso[i]) for i in range(3)
        )
        self.progreso_paso = 0.0

        self.consola.append(
            f"-> Ciclo {self.ciclo_actual} | Paso {self.paso_idx + 1:02d}/{len(self.secuencia):02d}: "
            f"({p['J1']}°, {p['J2']}°, {p['J3']}°)"
        )
        self.actualizar_estado_remoto()
        self.timer_play.start()

    def tick_reproduccion(self):
        if not self.reproduciendo:
            self.timer_play.stop()
            return

        if self.dist_max_paso <= 0.1:
            self.progreso_paso = 1.0
        else:
            vel = self.slider_velocidad.value()  # 1 (muy suave) a 10 (rápido)
            grados_por_tick = vel * 0.5          # 25°/s hasta 250°/s
            self.progreso_paso += grados_por_tick / self.dist_max_paso
            if self.progreso_paso >= 1.0:
                self.progreso_paso = 1.0

        s1 = self.inicio_paso[0] + (self.objetivo_paso[0] - self.inicio_paso[0]) * self.progreso_paso
        s2 = self.inicio_paso[1] + (self.objetivo_paso[1] - self.inicio_paso[1]) * self.progreso_paso
        s3 = self.inicio_paso[2] + (self.objetivo_paso[2] - self.inicio_paso[2]) * self.progreso_paso

        self.escribir_servos(s1, s2, s3)
        self.actualizar_controles_ui(s1, s2, s3)

        if self.progreso_paso >= 1.0:
            self.timer_play.stop()
            delay_ms = int(round(self.spin_delay.value() * 1000))
            if delay_ms > 0:
                self.timer_espera.start(delay_ms)
            else:
                self.avanzar_siguiente_paso()

    def avanzar_siguiente_paso(self):
        if not self.reproduciendo:
            return

        self.paso_idx += 1
        if self.paso_idx >= len(self.secuencia):
            if self.chk_bucle.isChecked() or self.ciclo_actual < self.spin_ciclos.value():
                self.paso_idx = 0
                self.ciclo_actual += 1
                self.preparar_paso_actual()
            else:
                self.detener_secuencia(manual=False)
        else:
            self.preparar_paso_actual()

    def detener_secuencia(self, manual=True):
        self.reproduciendo = False
        self.timer_play.stop()
        self.timer_espera.stop()
        self.bloquear_edicion_manual(False)
        self.actualizar_estado_remoto()
        if manual:
            self.consola.append("[STOP] Secuencia detenida.")
        else:
            self.consola.append("=== SECUENCIA FINALIZADA CORRECTAMENTE ===")

    # ==================== COMANDOS REMOTOS DESDE EL APK ====================
    def _procesar_comando_remoto(self, cmd):
        accion = cmd.get("accion")

        if accion == "mover":
            if self.reproduciendo:
                return
            s1 = max(0, min(180, int(round(float(cmd.get("s1", self.dial_base.value()))))))
            s2 = max(0, min(180, int(round(float(cmd.get("s2", self.dial_hombro.value()))))))
            s3 = max(0, min(180, int(round(float(cmd.get("s3", self.dial_codo.value()))))))
            self.actualizar_controles_ui(s1, s2, s3)
            if self.chk_tiempo_real.isChecked():
                self.escribir_servos(s1, s2, s3)

        elif accion == "home":
            self.ir_a_home()

        elif accion == "guardar_paso":
            if not self.reproduciendo:
                self.guardar_paso_actual()

        elif accion == "agregar_home":
            if not self.reproduciendo:
                self.agregar_paso_home()

        elif accion == "borrar_paso":
            idx = int(cmd.get("index", -1))
            self.borrar_paso_por_indice(idx)

        elif accion == "limpiar":
            self.limpiar_secuencia()

        elif accion == "ir_paso":
            idx = int(cmd.get("index", -1))
            self.ir_a_paso_indice(idx)

        elif accion == "play":
            self.iniciar_secuencia()

        elif accion == "stop":
            self.detener_secuencia(manual=True)

        elif accion == "config":
            if "delay" in cmd:
                val = max(0.0, min(15.0, float(cmd["delay"])))
                self.spin_delay.blockSignals(True)
                self.spin_delay.setValue(val)
                self.spin_delay.blockSignals(False)
            if "velocidad" in cmd:
                val = max(1, min(10, int(round(float(cmd["velocidad"])))))
                self.slider_velocidad.blockSignals(True)
                self.slider_velocidad.setValue(val)
                self.slider_velocidad.blockSignals(False)
                self.lbl_vel_val.setText(f"{val} / 10")
            if "ciclos" in cmd:
                val = max(1, min(99, int(round(float(cmd["ciclos"])))))
                self.spin_ciclos.blockSignals(True)
                self.spin_ciclos.setValue(val)
                self.spin_ciclos.blockSignals(False)
            if "bucle" in cmd:
                val = bool(cmd["bucle"])
                self.chk_bucle.blockSignals(True)
                self.chk_bucle.setChecked(val)
                self.chk_bucle.blockSignals(False)
                self.spin_ciclos.setEnabled(not val)
            if "tiempo_real" in cmd:
                val = bool(cmd["tiempo_real"])
                self.chk_tiempo_real.blockSignals(True)
                self.chk_tiempo_real.setChecked(val)
                self.chk_tiempo_real.blockSignals(False)
            self.actualizar_estado_remoto()

    # ==================== VISOR 3D + SERVIDOR APK (USB / WI-FI) ====================
    def _obtener_ip_local(self):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("8.8.8.8", 80))
            ip = s.getsockname()[0]
            s.close()
            return ip
        except Exception:
            return "127.0.0.1"

    def intentar_adb_reverse(self):
        adb_exe = shutil.which("adb")
        if not adb_exe:
            return False
        try:
            kwargs = {"capture_output": True, "text": True, "timeout": 3}
            if os.name == "nt":
                kwargs["creationflags"] = subprocess.CREATE_NO_WINDOW
            res = subprocess.run(
                [adb_exe, "reverse", f"tcp:{self.puerto_servidor}", f"tcp:{self.puerto_servidor}"],
                **kwargs
            )
            if res.returncode == 0:
                self.consola.append(f"[USB APK] Puente ADB listo en puerto {self.puerto_servidor}.")
                return True
        except Exception:
            pass
        return False

    def iniciar_servidor_3d(self):
        if self.servidor_3d is not None:
            return

        ventana = self

        class HandlerRobot(BaseHTTPRequestHandler):
            def _enviar_cors(self):
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type")

            def _enviar_json(self, codigo, data):
                payload = json.dumps(data, ensure_ascii=False).encode("utf-8")
                self.send_response(codigo)
                self._enviar_cors()
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)

            def _leer_json(self):
                length = int(self.headers.get("Content-Length", "0") or 0)
                if length <= 0:
                    return {}
                return json.loads(self.rfile.read(length).decode("utf-8"))

            def do_OPTIONS(self):
                self.send_response(204)
                self._enviar_cors()
                self.end_headers()

            def do_GET(self):
                ruta = self.path.split("?")[0]
                if ruta == "/estado":
                    self._enviar_json(200, ventana.estado_remoto)
                elif ruta in ("/", "/index.html", "/visor_3d.html"):
                    try:
                        with open(ventana.ruta_visor_3d, "rb") as f:
                            contenido = f.read()
                        self.send_response(200)
                        self._enviar_cors()
                        self.send_header("Content-Type", "text/html; charset=utf-8")
                        self.send_header("Content-Length", str(len(contenido)))
                        self.end_headers()
                        self.wfile.write(contenido)
                    except OSError:
                        self.send_error(404, "No se encontro visor_3d.html")
                elif ruta in ("/control", "/control/"):
                    try:
                        with open(ventana.ruta_control_movil, "rb") as f:
                            contenido = f.read()
                        self.send_response(200)
                        self._enviar_cors()
                        self.send_header("Content-Type", "text/html; charset=utf-8")
                        self.send_header("Content-Length", str(len(contenido)))
                        self.end_headers()
                        self.wfile.write(contenido)
                    except OSError:
                        self.send_error(404, "No se encontro index.html del control movil")
                else:
                    self.send_error(404)

            def do_POST(self):
                ruta = self.path.split("?")[0]
                try:
                    body = self._leer_json()
                except Exception as e:
                    self._enviar_json(400, {"ok": False, "error": f"JSON inválido: {e}"})
                    return

                rutas_simples = {
                    "/home": "home",
                    "/guardar_paso": "guardar_paso",
                    "/guardar": "guardar_paso",
                    "/agregar_home": "agregar_home",
                    "/limpiar": "limpiar",
                    "/play": "play",
                    "/stop": "stop",
                }

                if ruta == "/mover":
                    ventana.senal_comando_remoto.emit({
                        "accion": "mover",
                        "s1": body.get("s1", ventana.estado_remoto.get("s1", 90)),
                        "s2": body.get("s2", ventana.estado_remoto.get("s2", 90)),
                        "s3": body.get("s3", ventana.estado_remoto.get("s3", 90)),
                    })
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/borrar_paso":
                    ventana.senal_comando_remoto.emit({"accion": "borrar_paso", "index": body.get("index", -1)})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/ir_paso":
                    ventana.senal_comando_remoto.emit({"accion": "ir_paso", "index": body.get("index", -1)})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/config":
                    cmd = dict(body)
                    cmd["accion"] = "config"
                    ventana.senal_comando_remoto.emit(cmd)
                    self._enviar_json(200, {"ok": True})
                elif ruta in rutas_simples:
                    ventana.senal_comando_remoto.emit({"accion": rutas_simples[ruta]})
                    self._enviar_json(200, {"ok": True})
                else:
                    self._enviar_json(404, {"ok": False, "error": "Ruta no encontrada"})

            def log_message(self, format, *args):
                pass

        try:
            self.servidor_3d = ThreadingHTTPServer(("0.0.0.0", self.puerto_servidor), HandlerRobot)
        except OSError:
            self.servidor_3d = ThreadingHTTPServer(("0.0.0.0", 0), HandlerRobot)

        self.puerto_servidor = self.servidor_3d.server_address[1]
        self.url_visor_3d = f"http://127.0.0.1:{self.puerto_servidor}/"
        ip_local = self._obtener_ip_local()
        hilo = threading.Thread(target=self.servidor_3d.serve_forever, daemon=True)
        hilo.start()
        self.consola.append(
            f"[SERVIDOR ACTIVO] Puerto {self.puerto_servidor} | "
            f"USB: 127.0.0.1:{self.puerto_servidor} | Wi-Fi: {ip_local}:{self.puerto_servidor}"
        )

    def _buscar_navegador_app(self):
        candidatos = [
            shutil.which("msedge"),
            shutil.which("chrome"),
            r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe",
            r"C:\Program Files\Microsoft\Edge\Application\msedge.exe",
            r"C:\Program Files\Google\Chrome\Application\chrome.exe",
            r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe",
        ]
        for ruta in candidatos:
            if ruta and os.path.exists(ruta):
                return ruta
        return None

    def abrir_visor_3d(self):
        if not os.path.exists(self.ruta_visor_3d):
            QMessageBox.warning(
                self, "Visor 3D",
                "No se encontró visor_3d.html en la misma carpeta que brazo_robotico_3gdl.py."
            )
            return
        try:
            self.iniciar_servidor_3d()
            exe = self._buscar_navegador_app()
            if exe:
                subprocess.Popen([exe, f"--app={self.url_visor_3d}", "--window-size=900,650"])
                self.consola.append(f"[VISOR 3D] Ventana abierta ({self.url_visor_3d})")
            else:
                webbrowser.open(self.url_visor_3d)
                self.consola.append(f"[VISOR 3D] Abierto en navegador ({self.url_visor_3d})")
        except Exception as e:
            self.consola.append(f"[ERROR VISOR 3D] No se pudo abrir: {e}")

    # ==================== GUARDAR / CARGAR RUTINAS CSV ====================
    def guardar_rutina_csv(self):
        if not self.secuencia:
            QMessageBox.information(self, "Secuencia vacía", "Agrega al menos un paso antes de guardar.")
            return

        carpeta = os.path.dirname(os.path.abspath(__file__))
        ruta, _ = QFileDialog.getSaveFileName(
            self, "Guardar Rutina", os.path.join(carpeta, "rutina_brazo.csv"), "Archivos CSV (*.csv)"
        )
        if not ruta:
            return

        try:
            with open(ruta, "w", newline="", encoding="utf-8") as f:
                writer = csv.DictWriter(f, fieldnames=["paso", "J1", "J2", "J3"])
                writer.writeheader()
                for i, p in enumerate(self.secuencia, start=1):
                    writer.writerow({"paso": i, "J1": p["J1"], "J2": p["J2"], "J3": p["J3"]})
            self.consola.append(f"[CSV GUARDADO] {os.path.basename(ruta)} ({len(self.secuencia)} pasos).")
        except Exception as e:
            QMessageBox.warning(self, "Error al guardar", f"No se pudo guardar el archivo:\n{e}")

    def cargar_rutina_csv(self):
        carpeta = os.path.dirname(os.path.abspath(__file__))
        ruta, _ = QFileDialog.getOpenFileName(
            self, "Cargar Rutina", carpeta, "Archivos CSV (*.csv)"
        )
        if not ruta:
            return

        try:
            nueva_lista = []
            with open(ruta, "r", encoding="utf-8") as f:
                reader = csv.DictReader(f)
                for fila in reader:
                    nueva_lista.append({
                        "J1": int(float(fila["J1"])),
                        "J2": int(float(fila["J2"])),
                        "J3": int(float(fila["J3"]))
                    })
            if not nueva_lista:
                raise ValueError("El archivo no contiene pasos.")

            self.secuencia = nueva_lista
            self.refrescar_lista_pasos()
            self.consola.append(f"[CSV CARGADO] {os.path.basename(ruta)} ({len(self.secuencia)} pasos).")
        except Exception as e:
            QMessageBox.warning(self, "Error al cargar", f"Formato de CSV inválido:\n{e}")

    def closeEvent(self, event):
        self.timer_vivo.stop()
        self.timer_play.stop()
        self.timer_espera.stop()
        if self.servidor_3d:
            try:
                self.servidor_3d.shutdown()
                self.servidor_3d.server_close()
            except Exception:
                pass
        if self.board:
            try:
                self.board.exit()
            except Exception:
                pass
        event.accept()


if __name__ == "__main__":
    app = QApplication(sys.argv)
    ventana = VentanaRobot()
    ventana.show()
    sys.exit(app.exec())