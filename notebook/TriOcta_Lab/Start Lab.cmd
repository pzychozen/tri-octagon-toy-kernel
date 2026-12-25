@echo off
setlocal
cd /d "%~dp0"
if /i "%CONDA_DEFAULT_ENV%"=="torment" goto ready
if exist "%USERPROFILE%\miniconda3\condabin\conda.bat" (
    call "%USERPROFILE%\miniconda3\condabin\conda.bat" activate torment
) else if exist "%USERPROFILE%\anaconda3\condabin\conda.bat" (
    call "%USERPROFILE%\anaconda3\condabin\conda.bat" activate torment
) else (
    call conda.bat activate torment
)
if errorlevel 1 goto problem
:ready
set PYTHONUTF8=1
set PYTHONDONTWRITEBYTECODE=1
python -B -u lab.py %*
if errorlevel 1 goto problem
exit /b 0
:problem
echo TriOcta Lab could not start. Check the message above.
echo See the root README for the Conda environment setup.
pause
exit /b 1

