"""Check final edition links, generated data, and the local notebook without using the network."""
import csv, hashlib, json, re, subprocess, sys
from pathlib import Path
from urllib.parse import unquote

here = Path(__file__).resolve().parent
app = here.parent/'TriOcta_Lab'
counts = json.loads((here/'counts.json').read_text())
pin = counts['commit']
repo = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'tmp/physics-83a7c0f5'
def read(name):
    with (here/(name+'.csv')).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
files = {r['path']:r for r in read('inventory')}
data = json.loads((app/'web'/'atlas-data.json').read_text('utf8'))
assert data['summary']==counts and data['pin']==pin
assert list(files)==[r[0] for r in data['files']]
assert len(files)==counts['files']
assert len({r['sha256'] for r in files.values()})==counts['unique_bytes']
assert len(read('archive_members'))==counts['members']
assert len(read('displays'))==sum(len(rows) for _,rows in data['displays'])
assert len(read('locators'))==len(data['locations'])
assert all(r['status']=='identical' and r['current_sha256']==r['reference_sha256'] for r in read('editions'))
tree=subprocess.check_output(['git','-C',str(repo),'ls-tree','-rz',pin,'--','papers','research','SRG_REDISCOVERY','kernel_physics'])
git_paths={entry.split(b'\t',1)[1].decode():entry.split(b'\t',1)[0].split()[-1].decode() for entry in tree.split(b'\0') if entry}
assert git_paths=={p:r['git_blob'] for p,r in files.items() if r['git_blob']}
for p,r in files.items():
    if p.startswith('Desktop/'):
        q=Path.home()/'Desktop/Research'/p[8:]
        assert hashlib.sha256(q.read_bytes()).hexdigest()==r['sha256'],p
bad=[]
checked=0
for md in [*here.glob('*.md'),app/'ATLAS.md']:
    for raw in re.findall(r'\]\((<[^>]+>|[^()\n]*(?:\([^()\n]*\)[^()\n]*)*)\)',md.read_text('utf-8')):
        name=unquote(raw.strip('<>').split('#')[0]).rstrip('/')
        if name.startswith('https://github.com/pzychozen/trioctagon-physics/'):
            if '/'+pin in name:
                key=name.split('/'+pin,1)[1].lstrip('/')
                ok=not key or key in git_paths or any(p.startswith(key+'/') for p in git_paths)
            else:
                ok=False
        elif name.startswith('https:'): continue
        else: ok=(md.parent/name).exists()
        checked+=1
        if not ok: bad.append((md.name,name))
print('Inventory, editions, desktop SHA-256, pinned Git tree and %d document links checked.'%checked)
for b in bad: print(b)
assert not bad
