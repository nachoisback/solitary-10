@echo off
setlocal
chcp 65001 >nul 2>nul
cd /d "%~dp0"

set "PY_CMD="
where py >nul 2>nul
if %ERRORLEVEL%==0 (
    py -3 -c "import sys" >nul 2>nul
    if %ERRORLEVEL%==0 set "PY_CMD=py -3"
)

if not defined PY_CMD (
    where python3 >nul 2>nul
    if %ERRORLEVEL%==0 set "PY_CMD=python3"
)

if not defined PY_CMD (
    where python >nul 2>nul
    if %ERRORLEVEL%==0 (
        python -c "import sys; assert sys.version_info.major >= 3" >nul 2>nul
        if %ERRORLEVEL%==0 set "PY_CMD=python"
    )
)

if not defined PY_CMD (
    echo Python 3 was not found on PATH.
    where winget >nul 2>nul
    if %ERRORLEVEL%==0 (
        echo Attempting to install Python 3.12 via winget...
        winget install -e --id Python.Python.3.12 --accept-package-agreements --accept-source-agreements
        if exist "%LOCALAPPDATA%\Programs\Python\Python312\python.exe" (
            set "PY_CMD=%LOCALAPPDATA%\Programs\Python\Python312\python.exe"
        )
    )
)

if not defined PY_CMD (
    echo.
    echo ERROR: Please install Python 3.10+ from https://www.python.org/downloads/
    echo and re-run run_windows.bat.
    pause
    exit /b 1
)

%PY_CMD% "%~dp0reproduce.py" --install --pause %*
exit /b %ERRORLEVEL%
