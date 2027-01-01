@echo off
setlocal
pushd "%~dp0"
call environment.cmd "%~1"
for %%f in (Forward11 Cadence Detector Signals Preparation) do (
  lean -DwarningAsError=true -o %%f.olean %%f.lean || exit /b 1
)
lean -DwarningAsError=true Audit.lean || exit /b 1
python -I -B evidence.py || exit /b 1
popd
endlocal
