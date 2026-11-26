#librerias
import os
import sys
import csv
import json
import math
import shutil
import socket
import subprocess
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import numpy as np #numpy


#-------------------------|INTENTO DE VARIABLES|-------------------

# Soporte automático para PyQt5 o PyQt6
try:
    from PyQt5 import uic
    from PyQt5.QtWidgets import (
        QApplication, QMainWindow, QTableWidgetItem,
        QHeaderView, QInputDialog, QMessageBox, QPushButton
    )
    from PyQt5.QtCore import Qt, QTimer, pyqtSignal
except ImportError:
    from PyQt6 import uic
    from PyQt6.QtWidgets import (
        QApplication, QMainWindow, QTableWidgetItem,
        QHeaderView, QInputDialog, QMessageBox, QPushButton
    )
    from PyQt6.QtCore import Qt, QTimer, pyqtSignal

# para pandas (sin pandas so usar el modulo csv nativo)
try:
    import pandas as pd  #pd = pandas
    PANDAS_OK = True
except ImportError:
    PANDAS_OK = False

# Soporte para Arduino con pyFirmata2 (sin conexion so simula pues) en lo que le metemos el firmata maxxxx ya ven chngao
try:
    from pyfirmata2 import Arduino
    FIRMATA_OK = True
except ImportError:
    FIRMATA_OK = False




#-----------------------------------|GUI|---------------------------------------------------
class VentanaRobot(QMainWindow): #ventana principal
    senal_comando_remoto = pyqtSignal(dict)

    def __init__(self):
        super().__init__()

        # GUI del Qt Designer
        ruta_ui = os.path.join(os.path.dirname(os.path.abspath(__file__)), "base.ui")
        uic.loadUi(ruta_ui, self)

        # parametros que nos dio el profe en el pdf
        self.d_base = 40.0          # altura de la base -> d = 40 mm
        self.d1 = 36.0 + self.d_base  # d1 = 36 + d = 76 mm
        self.a1 = 15.0              # cintura -> a1 = 15 mm
        self.a2 = 120.0             # brazo -> a2 = 120 mm
        self.a3 = 90.0              #  antebrazo -> a3 = 90 mm

        # variables de Arduino (pines PWM D9, D10, D11) y memoria
        self.board = None
        self.s1_pin = None # D9  - Base
        self.s2_pin = None  # D10 - Hombro
        self.s3_pin = None  # D11 - Codo
        self.memoria_posiciones = []  #para posiciones que se deseen hacer la guardacion
        self.archivo_csv = os.path.join(os.path.dirname(os.path.abspath(__file__)), "posiciones_guardadas.csv")
        self.ruta_visor_3d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "visor_3d.html")
        self.ruta_control_movil = os.path.abspath(
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "control_movil", "www", "index.html")
        )
        self.puerto_servidor = 8765
        self.secuencia = []
        self.reproduciendo = False
        self.paso_idx = -1
        self._stop_evento = threading.Event()
        self._hilo_seq = None
        self.cfg_delay = 1.0
        self.cfg_velocidad = 5
        self.cfg_ciclos = 1
        self.cfg_bucle = False
        self.cfg_tiempo_real = True
        self.estado_3d = {
            "s1": 90, "s2": 90, "s3": 90,
            "theta1": 0.0, "theta2": 0.0, "theta3": 0.0,
            "x": 15.0, "y": 0.0, "z": 286.0,
            "matriz": [[1.0, 0.0, 0.0, 15.0], [0.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 286.0], [0.0, 0.0, 0.0, 1.0]],
            "arduino_conectado": False,
            "puerto_arduino": None,
        }
        self.servidor_3d = None
        self.url_visor_3d = None
        self.senal_comando_remoto.connect(self._procesar_comando_remoto)

        # ajustar etiquetas del base.ui para los 3 GDL (Base, Hombro, Codo)
        self.lbl_base.setGeometry(20, 120, 110, 20)
        self.lbl_codo.setGeometry(140, 120, 110, 20)
        self.lbl_pinza.setGeometry(260, 120, 110, 20)

        # boton para abrir el modelo 3D en vivo (sin modificar base.ui)
        self.btn_visor_3d = QPushButton("Ver Modelo 3D", self.box_memoria)
        self.btn_visor_3d.setObjectName("btn_visor_3d")
        self.btn_visor_3d.setGeometry(20, 110, 290, 30)
        self.btn_visor_3d.setStyleSheet(
            "QPushButton { background-color: #6f42c1; color: white; border-radius: 4px; padding: 6px; font-weight: bold; }"
            "QPushButton:hover { background-color: #8356d8; }"
        )
        self.consola.setGeometry(20, 150, 290, 280)
        self.btn_visor_3d.clicked.connect(self.abrir_visor_3d)

        # tabla_matriz a 4x4 para mostrar rotación (3x3) + posicion (X, Y, Z)
        self.tabla_matriz.setRowCount(4) #fila
        self.tabla_matriz.setColumnCount(4) #columna
        self.tabla_matriz.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        self.tabla_matriz.verticalHeader().setSectionResizeMode(QHeaderView.Stretch)

        self.btn_calc_matriz.setText("cinematica inversa (con x, y, z)")

        # temporizador de 5 segundos para enviar los 3 servos simultaneamente al mover los dials
        self.timer_envio = QTimer(self)
        self.timer_envio.setSingleShot(True)
        self.timer_envio.setInterval(1000)  # 5000 ms = 5 segundos
        self.timer_envio.timeout.connect(self.enviar_posicion_robot)

        # dials y botones del .dewey a las funciones
        self.dial_base.valueChanged.connect(self.al_mover_dial)
        self.dial_codo.valueChanged.connect(self.al_mover_dial)  #all values of matrix
        self.dial_pinza.valueChanged.connect(self.al_mover_dial)

        self.btn_ejecutar.clicked.connect(self.enviar_posicion_robot) #mandarlo positions to robot
        self.btn_home.clicked.connect(self.ir_a_home) #posicion predefinida
        self.btn_guardar_pos.clicked.connect(self.guardar_posicion) #guardar posicion
        self.btn_ver_pos.clicked.connect(self.ver_guardadas) #ver posiciones guardadas
        self.btn_limpiar_datos.clicked.connect(self.limpiar_datos_ui) #limpiar datos de la interfaz (no se mueve, solo se limpia)
        self.btn_calc_matriz.clicked.connect(self.forzar_posicion_ik) #aun no disponible

        # posicion predefinida - tipo calibracion, un home, un inicio, el principio del fin° (90°, 90°, 90°)
        self.consola.append("===| SISTEMA DEL BRAZO ROBOTICO 3 GDL JARVIS 20/10 GOAT ALTARESOLUCION ULTRAMAMADISIMO INICIADO |===")
        self.consola.append(f"Parámetros D-H: d1={self.d1}mm, a1={self.a1}mm, a2={self.a2}mm, a3={self.a3}mm")
        self.conectar_arduino_auto()
        self.ir_a_home() #empezando desde el principio xd
        self.iniciar_servidor_3d()
        self.intentar_adb_reverse()







    # ==================== CONEXION ARDUINO (pyFirmata2) ====================
    def conectar_arduino_auto(self): #funcion pa conectar el arduino
        if not FIRMATA_OK: #sino esta conectado
            self.consola.append("[SIMULACION] pyFirmata2 no instalado, se correra en modo virtual.") #en lo que llega el max
            return
        try:
            self.board = Arduino(Arduino.AUTODETECT) #simulacion
            self.s1_pin = self.board.get_pin('d:9:s')
            self.s2_pin = self.board.get_pin('d:10:s')
            self.s3_pin = self.board.get_pin('d:11:s')
            self.consola.append(f"[OK] Arduino conectado en {self.board.name} (Pines D9, D10, D11).")
        except Exception:
            self.board = None
            self.consola.append("[MODO SIMULACION] Arduino no detectado por USB. Puedes probar la interfaz.")






    # ==================== MATEMATICAS (solucion.pdf del profe nehemias ahhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhhh) ====================
    #en 90| del servomotor, osea el fisico, el angulo D-H teta es 0° (brazo vertical)
    def servo_a_theta(self, angulo_servo): 
        return float(angulo_servo) - 90.0


    #de la teta al servo:
    def theta_a_servo(self, theta_deg):
        return int(round(max(0.0, min(180.0, theta_deg + 90.0))))


    #panel con la matriz (aun falta por acabar... :C)
    def matriz_dh(self, th_deg, d, a, al_deg):
        th = math.radians(th_deg)
        al = math.radians(al_deg)
        ct, st = math.cos(th), math.sin(th)
        ca, sa = math.cos(al), math.sin(al)
        return np.array([ #matriz
            [ct, -st * ca,  st * sa, a * ct],
            [st,  ct * ca, -ct * sa, a * st],
            [0.0,      sa,       ca,      d],
            [0.0,     0.0,      0.0,    1.0]
        ], dtype=float)


    #Funcion de la cinematica directa
    def calcular_cinematica_directa(self, t1_deg, t2_deg, t3_deg):
        #formulas del profe
        t1 = math.radians(t1_deg) #almaceno las variables originales de los grados de cada servo
        t2 = math.radians(t2_deg)
        t3 = math.radians(t3_deg)

        s1, c1 = math.sin(t1), math.cos(t1) #pasarlas al seno y coseno
        s2, c2 = math.sin(t2), math.cos(t2)
        s3, c3 = math.sin(t3), math.cos(t3)

        r_brazo = (90.0 * s2 * c3) + (90.0 * c2 * s3) + (120.0 * s2)
        x = c1 * r_brazo + 15.0 * c1
        y = s1 * r_brazo + 15.0 * s1
        z = (90.0 * c2 * c3) - (90.0 * s2 * s3) + (120.0 * c2) + self.d1

        # Matriz de transformación total T0^3 = A1 * A2 * A3
        A1 = self.matriz_dh(t1_deg, self.d1, self.a1, -90.0)
        A2 = self.matriz_dh(t2_deg - 90.0, 0.0, self.a2, 0.0)
        A3 = self.matriz_dh(t3_deg, 0.0, self.a3, 0.0)
        T03 = A1 @ A2 @ A3

        return x, y, z, T03

    # ==================== FUNCIONES DE LA INTERFAZ (base.ui) ====================
    def obtener_angulos_actuales(self):
        s1 = self.dial_base.value()
        s2 = self.dial_codo.value()
        s3 = self.dial_pinza.value()
        t1 = self.servo_a_theta(s1)
        t2 = self.servo_a_theta(s2)
        t3 = self.servo_a_theta(s3)
        return s1, s2, s3, t1, t2, t3

    def actualizar_interfaz(self):
        s1, s2, s3, t1, t2, t3 = self.obtener_angulos_actuales()

        # Actualizar los 3 textos debajo de los dials
        self.lbl_base.setText(f"Base: {s1}° (θ1:{t1:+.0f}°)")
        self.lbl_codo.setText(f"Hombro: {s2}° (θ2:{t2:+.0f}°)")
        self.lbl_pinza.setText(f"Codo: {s3}° (θ3:{t3:+.0f}°)")

        # Calcular cinemática y llenar tabla_matriz
        x, y, z, T03 = self.calcular_cinematica_directa(t1, t2, t3)
        matriz_limpia = [
            [0.0 if abs(float(T03[r, c])) < 1e-4 else round(float(T03[r, c]), 4) for c in range(4)]
            for r in range(4)
        ]
        self.estado_3d = {
            "s1": s1, "s2": s2, "s3": s3,
            "theta1": round(t1, 1), "theta2": round(t2, 1), "theta3": round(t3, 1),
            "x": round(x, 1), "y": round(y, 1), "z": round(z, 1),
            "matriz": matriz_limpia,
            "arduino_conectado": self.board is not None,
            "puerto_arduino": getattr(self.board, "name", None) if self.board else None,
        }

        for r in range(4):
            for c in range(4):
                val = T03[r, c]
                if abs(val) < 1e-4:
                    val = 0.0
                texto = f"{val:.2f}" if c == 3 else f"{val:.3f}"
                item = QTableWidgetItem(texto)
                item.setTextAlignment(Qt.AlignCenter)
                self.tabla_matriz.setItem(r, c, item)

        return s1, s2, s3, t1, t2, t3, x, y, z

    def al_mover_dial(self):
        self.actualizar_interfaz()
        # reinicia el retraso de 5s para mover los 3 servos simultaneamente sin presionar ejecutar
        self.timer_envio.start()

    def enviar_posicion_robot(self):
        if self.timer_envio.isActive():
            self.timer_envio.stop()

        s1, s2, s3, t1, t2, t3, x, y, z = self.actualizar_interfaz()

        if self.board is None and FIRMATA_OK:
            self.conectar_arduino_auto()

        if self.board and self.s1_pin and self.s2_pin and self.s3_pin:
            try:
                self.s1_pin.write(s1)
                self.s2_pin.write(s2)
                self.s3_pin.write(s3)
                estado_hw = "[ARDUINO PWM ENVIADO]"
            except Exception as e:
                estado_hw = f"[ERROR USB: {e}]"
                self.board = None
        else:
            estado_hw = "[SIMULACIÓN]"

        self.consola.append(
            f"{estado_hw} Servos(D9={s1}°, D10={s2}°, D11={s3}°) | "
            f"D-H(θ1={t1:+.0f}°, θ2={t2:+.0f}°, θ3={t3:+.0f}°) -> "
            f"TCP: X={x:.1f}, Y={y:.1f}, Z={z:.1f} mm"
        )
        if z < 0:
            self.consola.append("⚠ ALERTA: Coordenada Z < 0 mm (Choque con la mesa).")

    def ir_a_home(self):
        self.dial_base.blockSignals(True)
        self.dial_codo.blockSignals(True)
        self.dial_pinza.blockSignals(True)

        self.dial_base.setValue(90)
        self.dial_codo.setValue(90)
        self.dial_pinza.setValue(90)

        self.dial_base.blockSignals(False)
        self.dial_codo.blockSignals(False)
        self.dial_pinza.blockSignals(False)

        self.consola.append(">> Moviendo a HOME (Servos a 90° | Brazo vertical θ=0°)...")
        self.enviar_posicion_robot()

    def guardar_posicion(self):
        s1, s2, s3, t1, t2, t3, x, y, z = self.actualizar_interfaz()
        reg = {
            "id": len(self.memoria_posiciones) + 1,
            "S1_D9": s1, "S2_D10": s2, "S3_D11": s3,
            "theta1": round(t1, 1), "theta2": round(t2, 1), "theta3": round(t3, 1),
            "X_mm": round(x, 1), "Y_mm": round(y, 1), "Z_mm": round(z, 1)
        }
        self.memoria_posiciones.append(reg)

        # Guardar en CSV (usa pandas si está disponible, o csv nativo)
        if PANDAS_OK:
            pd.DataFrame(self.memoria_posiciones).to_csv(self.archivo_csv, index=False)
        else:
            with open(self.archivo_csv, "w", newline="", encoding="utf-8") as f:
                writer = csv.DictWriter(f, fieldnames=reg.keys())
                writer.writeheader()
                writer.writerows(self.memoria_posiciones)

        self.consola.append(
            f"[GUARDADO #{reg['id']}] S({s1}°, {s2}°, {s3}°) -> TCP({x:.1f}, {y:.1f}, {z:.1f}) mm"
        )

    def ver_guardadas(self):
        if not self.memoria_posiciones:
            self.consola.append("[MEMORIA VACÍA] Aún no has guardado posiciones.")
            return
        self.consola.append("--- POSICIONES GUARDADAS EN MEMORIA / CSV ---")
        for p in self.memoria_posiciones:
            self.consola.append(
                f"#{p['id']}: D9={p['S1_D9']}°, D10={p['S2_D10']}°, D11={p['S3_D11']}° | "
                f"X={p['X_mm']}mm, Y={p['Y_mm']}mm, Z={p['Z_mm']}mm"
            )

    def limpiar_datos_ui(self):
        self.memoria_posiciones.clear()
        self.consola.clear()
        self.consola.append("=== CONSOLA Y MEMORIA REINICIADAS ===")

    def forzar_posicion_ik(self):
        """Cinemática Inversa para calcular los ángulos desde una coordenada (X, Y, Z)"""
        _, _, _, _, _, _, x_act, y_act, z_act = self.actualizar_interfaz()
        texto, ok = QInputDialog.getText(
            self, "Cinemática Inversa (X, Y, Z)",
            "Ingresa las coordenadas deseadas X, Y, Z en mm separadas por coma:",
            text=f"{x_act:.1f}, {y_act:.1f}, {z_act:.1f}"
        )
        if not ok or not texto.strip():
            return
        try:
            x, y, z = [float(v.strip()) for v in texto.split(",")]
            rho = math.hypot(x, y)
            h = z - self.d1
            t1_deg = math.degrees(math.atan2(y, x))
            v = rho - self.a1
            u = h
            D = (u**2 + v**2 - self.a2**2 - self.a3**2) / (2.0 * self.a2 * self.a3)
            if abs(D) > 1.0:
                QMessageBox.warning(self, "Fuera de alcance", "La coordenada (X, Y, Z) está fuera del alcance del brazo.")
                return
            t3_rad = math.acos(max(-1.0, min(1.0, D)))
            t2_rad = math.atan2(v, u) - math.atan2(self.a3 * math.sin(t3_rad), self.a2 + self.a3 * math.cos(t3_rad))

            s1 = self.theta_a_servo(t1_deg)
            s2 = self.theta_a_servo(math.degrees(t2_rad))
            s3 = self.theta_a_servo(math.degrees(t3_rad))

            self.dial_base.blockSignals(True)
            self.dial_codo.blockSignals(True)
            self.dial_pinza.blockSignals(True)

            self.dial_base.setValue(s1)
            self.dial_codo.setValue(s2)
            self.dial_pinza.setValue(s3)

            self.dial_base.blockSignals(False)
            self.dial_codo.blockSignals(False)
            self.dial_pinza.blockSignals(False)
            self.enviar_posicion_robot()
        except Exception as e:
            QMessageBox.warning(self, "Formato inválido", f"Escribe 3 números separados por coma (ej: 120, 0, 180).\nDetalle: {e}")

    # ==================== VISOR 3D + CONTROL REMOTO (CABLE USB / WI-FI) ====================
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
            res = subprocess.run(
                [adb_exe, "reverse", f"tcp:{self.puerto_servidor}", f"tcp:{self.puerto_servidor}"],
                capture_output=True, text=True, timeout=3
            )
            if res.returncode == 0:
                self.consola.append(f"[USB ADB] Puente activo en puerto {self.puerto_servidor} (listo para Cable USB).")
                return True
        except Exception:
            pass
        return False

    def _calcular_ik_servos(self, x, y, z):
        rho = math.hypot(x, y)
        h = z - self.d1
        t1_deg = math.degrees(math.atan2(y, x))
        v = rho - self.a1
        u = h
        D = (u**2 + v**2 - self.a2**2 - self.a3**2) / (2.0 * self.a2 * self.a3)
        if abs(D) > 1.0:
            raise ValueError("La coordenada (X, Y, Z) está fuera del alcance del brazo.")
        t3_rad = math.acos(max(-1.0, min(1.0, D)))
        t2_rad = math.atan2(v, u) - math.atan2(self.a3 * math.sin(t3_rad), self.a2 + self.a3 * math.cos(t3_rad))
        s1 = self.theta_a_servo(t1_deg)
        s2 = self.theta_a_servo(math.degrees(t2_rad))
        s3 = self.theta_a_servo(math.degrees(t3_rad))
        return s1, s2, s3

    def _aplicar_servos_remoto(self, s1, s2, s3, enviar=True):
        s1 = int(round(max(0, min(180, s1))))
        s2 = int(round(max(0, min(180, s2))))
        s3 = int(round(max(0, min(180, s3))))

        self.dial_base.blockSignals(True)
        self.dial_codo.blockSignals(True)
        self.dial_pinza.blockSignals(True)

        self.dial_base.setValue(s1)
        self.dial_codo.setValue(s2)
        self.dial_pinza.setValue(s3)

        self.dial_base.blockSignals(False)
        self.dial_codo.blockSignals(False)
        self.dial_pinza.blockSignals(False)

        if enviar:
            self.enviar_posicion_robot()
        else:
            self.actualizar_interfaz()

    def _iniciar_reproduccion(self):
        if self.reproduciendo or not self.secuencia:
            return
        self.reproduciendo = True
        self._stop_evento.clear()
        self.consola.append(f"[SECUENCIA] Iniciando reproducción ({len(self.secuencia)} pasos)...")

        def _worker():
            try:
                ciclo = 0
                while not self._stop_evento.is_set():
                    ciclo += 1
                    for idx, paso in enumerate(list(self.secuencia)):
                        if self._stop_evento.is_set():
                            break
                        self.paso_idx = idx
                        origen = (
                            int(self.estado_3d["s1"]),
                            int(self.estado_3d["s2"]),
                            int(self.estado_3d["s3"]),
                        )
                        destino = (int(paso["J1"]), int(paso["J2"]), int(paso["J3"]))
                        vel = max(1, min(10, int(self.cfg_velocidad)))
                        # Interpolación suave según velocidad (1 = muy suave, 10 = directo)
                        pasos_interp = max(1, 22 - vel * 2)
                        pausa_interp = 0.025
                        for k in range(1, pasos_interp + 1):
                            if self._stop_evento.is_set():
                                break
                            frac = k / pasos_interp
                            s1 = round(origen[0] + (destino[0] - origen[0]) * frac)
                            s2 = round(origen[1] + (destino[1] - origen[1]) * frac)
                            s3 = round(origen[2] + (destino[2] - origen[2]) * frac)
                            self.senal_comando_remoto.emit({
                                "accion": "mover", "s1": s1, "s2": s2, "s3": s3, "enviar": True
                            })
                            if self._stop_evento.wait(pausa_interp):
                                break
                        if self._stop_evento.is_set():
                            break
                        espera = max(0.0, float(self.cfg_delay))
                        if espera > 0 and self._stop_evento.wait(espera):
                            break
                    if not self.cfg_bucle and ciclo >= max(1, int(self.cfg_ciclos)):
                        break
            finally:
                self.reproduciendo = False
                self.paso_idx = -1

        self._hilo_seq = threading.Thread(target=_worker, daemon=True)
        self._hilo_seq.start()

    def _detener_reproduccion(self):
        if self.reproduciendo:
            self._stop_evento.set()
            self.reproduciendo = False
            self.paso_idx = -1
            self.consola.append("[SECUENCIA] Reproducción detenida (STOP).")

    def _procesar_comando_remoto(self, cmd):
        accion = cmd.get("accion")
        if accion == "mover":
            self._aplicar_servos_remoto(
                cmd.get("s1", self.dial_base.value()),
                cmd.get("s2", self.dial_codo.value()),
                cmd.get("s3", self.dial_pinza.value()),
                enviar=cmd.get("enviar", self.cfg_tiempo_real),
            )
        elif accion == "home":
            self._detener_reproduccion()
            self.ir_a_home()
        elif accion == "stop":
            self._detener_reproduccion()
        elif accion == "play":
            self._iniciar_reproduccion()
        elif accion == "guardar":
            self.guardar_posicion()
        elif accion == "guardar_paso":
            s1, s2, s3, *_ = self.obtener_angulos_actuales()
            self.secuencia.append({"J1": s1, "J2": s2, "J3": s3})
            self.guardar_posicion()
        elif accion == "agregar_home":
            self.secuencia.append({"J1": 90, "J2": 90, "J3": 90})
            self.consola.append(f"[SECUENCIA] Paso HOME agregado (#{len(self.secuencia)}).")
        elif accion == "ir_paso":
            idx = cmd.get("index", -1)
            if 0 <= idx < len(self.secuencia):
                p = self.secuencia[idx]
                self._aplicar_servos_remoto(p["J1"], p["J2"], p["J3"], enviar=True)
        elif accion == "borrar_paso":
            idx = cmd.get("index", -1)
            if 0 <= idx < len(self.secuencia):
                self.secuencia.pop(idx)
                self.consola.append(f"[SECUENCIA] Paso #{idx + 1} eliminado.")
        elif accion == "limpiar":
            self._detener_reproduccion()
            self.secuencia.clear()
            self.limpiar_datos_ui()
        elif accion == "ir_posicion":
            pos_id = cmd.get("id")
            for p in self.memoria_posiciones:
                if p["id"] == pos_id:
                    self._aplicar_servos_remoto(p["S1_D9"], p["S2_D10"], p["S3_D11"], enviar=True)
                    break
        elif accion == "config":
            if "delay" in cmd:
                self.cfg_delay = max(0.0, min(15.0, float(cmd["delay"])))
            if "velocidad" in cmd:
                self.cfg_velocidad = max(1, min(10, int(cmd["velocidad"])))
            if "ciclos" in cmd:
                self.cfg_ciclos = max(1, min(99, int(cmd["ciclos"])))
            if "bucle" in cmd:
                self.cfg_bucle = bool(cmd["bucle"])
            if "tiempo_real" in cmd:
                self.cfg_tiempo_real = bool(cmd["tiempo_real"])

    def iniciar_servidor_3d(self):
        if self.servidor_3d is not None:
            return

        ventana = self

        class HandlerVisor3D(BaseHTTPRequestHandler):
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
                raw = self.rfile.read(length)
                return json.loads(raw.decode("utf-8"))

            def do_OPTIONS(self):
                self.send_response(204)
                self._enviar_cors()
                self.end_headers()

            def do_GET(self):
                ruta = self.path.split("?")[0]
                if ruta == "/estado":
                    data = dict(ventana.estado_3d)
                    data["posiciones"] = list(ventana.memoria_posiciones)
                    data["secuencia"] = list(ventana.secuencia)
                    data["paso_idx"] = ventana.paso_idx
                    data["reproduciendo"] = ventana.reproduciendo
                    data["delay"] = ventana.cfg_delay
                    data["velocidad"] = ventana.cfg_velocidad
                    data["ciclos"] = ventana.cfg_ciclos
                    data["bucle"] = ventana.cfg_bucle
                    data["tiempo_real"] = ventana.cfg_tiempo_real
                    self._enviar_json(200, data)
                elif ruta == "/posiciones":
                    self._enviar_json(200, {"posiciones": list(ventana.memoria_posiciones)})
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
                        self.send_error(404, "No se encontro control_movil/www/index.html")
                else:
                    self.send_error(404)

            def do_POST(self):
                ruta = self.path.split("?")[0]
                try:
                    body = self._leer_json()
                except Exception as e:
                    self._enviar_json(400, {"ok": False, "error": f"JSON inválido: {e}"})
                    return

                if ruta == "/mover":
                    s1 = float(body.get("s1", ventana.estado_3d["s1"]))
                    s2 = float(body.get("s2", ventana.estado_3d["s2"]))
                    s3 = float(body.get("s3", ventana.estado_3d["s3"]))
                    enviar = bool(body.get("enviar", ventana.cfg_tiempo_real))
                    ventana.senal_comando_remoto.emit({
                        "accion": "mover", "s1": s1, "s2": s2, "s3": s3, "enviar": enviar
                    })
                    self._enviar_json(200, {"ok": True, "s1": int(round(s1)), "s2": int(round(s2)), "s3": int(round(s3))})
                elif ruta == "/home":
                    ventana.senal_comando_remoto.emit({"accion": "home"})
                    self._enviar_json(200, {"ok": True, "s1": 90, "s2": 90, "s3": 90})
                elif ruta == "/stop":
                    ventana.senal_comando_remoto.emit({"accion": "stop"})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/play":
                    ventana.senal_comando_remoto.emit({"accion": "play"})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/guardar_paso":
                    ventana.senal_comando_remoto.emit({"accion": "guardar_paso"})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/agregar_home":
                    ventana.senal_comando_remoto.emit({"accion": "agregar_home"})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/ir_paso":
                    idx = int(body.get("index", -1))
                    ventana.senal_comando_remoto.emit({"accion": "ir_paso", "index": idx})
                    self._enviar_json(200, {"ok": True, "index": idx})
                elif ruta == "/borrar_paso":
                    idx = int(body.get("index", -1))
                    ventana.senal_comando_remoto.emit({"accion": "borrar_paso", "index": idx})
                    self._enviar_json(200, {"ok": True, "index": idx})
                elif ruta == "/config":
                    cfg = {"accion": "config"}
                    for k in ("delay", "velocidad", "ciclos", "bucle", "tiempo_real"):
                        if k in body:
                            cfg[k] = body[k]
                    ventana.senal_comando_remoto.emit(cfg)
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/ik":
                    try:
                        x = float(body["x"])
                        y = float(body["y"])
                        z = float(body["z"])
                        s1, s2, s3 = ventana._calcular_ik_servos(x, y, z)
                        ventana.senal_comando_remoto.emit({
                            "accion": "mover", "s1": s1, "s2": s2, "s3": s3, "enviar": True
                        })
                        self._enviar_json(200, {"ok": True, "s1": s1, "s2": s2, "s3": s3})
                    except Exception as e:
                        self._enviar_json(400, {"ok": False, "error": str(e)})
                elif ruta == "/guardar":
                    ventana.senal_comando_remoto.emit({"accion": "guardar"})
                    self._enviar_json(200, {"ok": True})
                elif ruta == "/ir_posicion":
                    pos_id = body.get("id")
                    ventana.senal_comando_remoto.emit({"accion": "ir_posicion", "id": pos_id})
                    self._enviar_json(200, {"ok": True, "id": pos_id})
                elif ruta == "/limpiar":
                    ventana.senal_comando_remoto.emit({"accion": "limpiar"})
                    self._enviar_json(200, {"ok": True})
                else:
                    self._enviar_json(404, {"ok": False, "error": "Ruta no encontrada"})

            def log_message(self, format, *args):
                pass  # evita llenar la terminal con logs HTTP

        try:
            self.servidor_3d = ThreadingHTTPServer(("0.0.0.0", self.puerto_servidor), HandlerVisor3D)
        except OSError:
            self.servidor_3d = ThreadingHTTPServer(("0.0.0.0", 0), HandlerVisor3D)
        self.puerto_servidor = self.servidor_3d.server_address[1]
        self.url_visor_3d = f"http://127.0.0.1:{self.puerto_servidor}/"
        ip_local = self._obtener_ip_local()
        hilo = threading.Thread(target=self.servidor_3d.serve_forever, daemon=True)
        hilo.start()
        self.consola.append(
            f"[CONTROL REMOTO ACTIVO] Puerto {self.puerto_servidor} | "
            f"Cable USB: http://127.0.0.1:{self.puerto_servidor} | "
            f"Wi-Fi: http://{ip_local}:{self.puerto_servidor} (Web: /control)"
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
            QMessageBox.warning(self, "Visor 3D", "No se encontró el archivo visor_3d.html.")
            return
        try:
            self.iniciar_servidor_3d()
            exe = self._buscar_navegador_app()
            if exe:
                subprocess.Popen([exe, f"--app={self.url_visor_3d}", "--window-size=900,650"])
                self.consola.append(f"[VISOR 3D] Ventana independiente abierta ({self.url_visor_3d})")
            else:
                webbrowser.open(self.url_visor_3d)
                self.consola.append(f"[VISOR 3D] Modelo 3D abierto en {self.url_visor_3d}")
        except Exception as e:
            self.consola.append(f"[ERROR VISOR 3D] No se pudo abrir: {e}")

    def closeEvent(self, event):
        self._stop_evento.set()
        if self.timer_envio.isActive():
            self.timer_envio.stop()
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