"""Optional check for native regeneration."""
from pathlib import Path
import clock27 as c, zlib,base64,textwrap
b=Path("prepared.bin").read_bytes()
assert len(b)==513*5000
i=c.SEEDS.index(275204)*5000
assert b[:5000]==c.DATA[i:i+5000]
body=b[5000:]
out=Path("fresh.b64")
encoded='\n'.join(textwrap.wrap(base64.b64encode(zlib.compress(body,9)).decode(),96))+'\n'
if out.is_file():
    assert body==zlib.decompress(base64.b64decode(out.read_text()))
else:
    out.write_text(encoded)
print("512 additional tapes and one matching reference")
