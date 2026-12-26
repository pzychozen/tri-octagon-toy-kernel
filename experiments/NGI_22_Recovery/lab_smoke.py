"""Test a fresh loopback-only Lab using a new port and disposable Firefox profile."""
from pathlib import Path
import subprocess, sys, tempfile
from urllib.request import urlopen
root=Path(__file__).resolve().parent
lab=root.parent/'NGI_PAPER_BY_PAPER_20261224_01/TriOcta_Lab'
if not lab.exists():
    lab=root.parents[1]/'notebook/TriOcta_Lab'
with tempfile.TemporaryDirectory(prefix='PinLab-',ignore_cleanup_errors=True) as profile:
    server=subprocess.Popen([sys.executable,'-B','lab.py','--no-browser','--port','0'],cwd=lab,stdout=subprocess.PIPE,text=True)
    try:
        url=next(line.strip() for line in server.stdout if line.startswith('http://127.0.0.1:'))
        assert b"launchObserver" in urlopen(url+'cube.js').read()
        assert b"listening.html" in urlopen(url+'rhombic.html').read()
        assert b"recovery.html" in urlopen(url+'listening.html').read()
        assert b"recovery.js" in urlopen(url+'recovery.html').read()
        subprocess.run(['node','browser.mjs',profile,url+'recovery.html'],check=True,cwd=root)
    finally:
        server.terminate()
        server.wait(timeout=12)
print('Local Lab smoke check passed')
