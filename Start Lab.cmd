@echo off
setlocal
cd /d "%~dp0notebook\TriOcta_Lab"
if errorlevel 1 exit /b 1
call "Start Lab.cmd" %*
exit /b %errorlevel%
