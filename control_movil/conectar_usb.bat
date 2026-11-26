@echo off
echo ============================================
echo  JARVIS 3GDL - Puente USB (adb reverse)
echo ============================================
where adb >nul 2>nul
if %errorlevel% neq 0 (
    echo [ERROR] No se encontro 'adb' en el PATH.
    echo Instala Android Platform-Tools o abre Android Studio.
    echo Descarga ligera: https://developer.android.com/tools/releases/platform-tools
    pause
    exit /b 1
)
adb devices
adb reverse tcp:8765 tcp:8765
if %errorlevel% equ 0 (
    echo.
    echo [OK] Puente USB activo en puerto 8765!
    echo Abre el APK JARVIS 3GDL en tu celular y selecciona "Cable USB".
) else (
    echo.
    echo [ERROR] Conecta tu celular por cable USB y activa "Depuracion USB".
)
pause
