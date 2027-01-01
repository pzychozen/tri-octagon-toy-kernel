@echo off
rem Call this inside the activated torment environment.
set "K=%~dp0..\tri-octagon-toy-kernel\lean"
if exist "%~dp0..\..\..\lean\TriOctagon\Native.lean" set "K=%~dp0..\..\..\lean"
if not "%~1"=="" set "K=%~1"
set "LP=%K%\.lake\packages"
set "LEAN_PATH=%~dp0;%K%\.lake\build\lib\lean;%LP%\mathlib\.lake\build\lib\lean;%LP%\batteries\.lake\build\lib\lean;%LP%\aesop\.lake\build\lib\lean;%LP%\Qq\.lake\build\lib\lean;%LP%\proofwidgets\.lake\build\lib\lean;%LP%\importGraph\.lake\build\lib\lean;%LP%\LeanSearchClient\.lake\build\lib\lean;%LP%\plausible\.lake\build\lib\lean;%LP%\Cli\.lake\build\lib\lean"
