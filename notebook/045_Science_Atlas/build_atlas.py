"""Offline source audit. Only Git objects and Desktop/1..4 are input; never execute source code."""
import csv, hashlib, io, json, logging, os, re, subprocess, sys, zipfile
from collections import Counter, defaultdict
from pathlib import Path
from bisect import bisect_right
from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
REF = HERE.parents[2]/'research_reference/TRIOCTAGON_RESEARCH_MANUAL_01_R2/accepted/candidate_atlas'
WEB = HERE.parent/'TriOcta_Lab/web'
PIN = '83a7c0f5e21e1314a7fcf542dafebd2556433ff7'
ROOTS = ['SRG_REDISCOVERY','kernel_physics','papers','research']
REPO = Path(sys.argv[1]) if len(sys.argv)>1 else HERE.parent/'tmp/physics-83a7c0f5'
DESK = Path(sys.argv[2]) if len(sys.argv)>2 else Path.home()/'Desktop/Research'
logging.getLogger('pypdf').setLevel(logging.ERROR)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def manual(name, key):
    return json.loads((REF/(name+'.json')).read_text('utf-8-sig'))[key]
def save(name, rows):
    with (HERE/(name+'.csv')).open('w', newline='', encoding='utf-8-sig') as f:
        w=csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        for row in rows:
            w.writerow({k:("'"+v if isinstance(v,str) and v.startswith(('=','+','-','@')) else v) for k,v in row.items()})
def src():
    cmd=['git','-C',str(REPO)]
    tree=subprocess.check_output(cmd+['ls-tree','-r','-z',PIN,'--',*ROOTS])
    with subprocess.Popen(cmd+['cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for entry in tree.split(b'\0')[:-1]:
            meta,path=entry.split(b'\t',1)
            oid=meta.split()[-1]
            p.stdin.write(oid+b'\n')
            p.stdin.flush()
            obj,kind,size=p.stdout.readline().split()
            assert obj==oid and kind==b'blob'
            data=p.stdout.read(int(size))
            assert p.stdout.read(1)==b'\n'
            yield path.decode(), oid.decode(), data
        p.stdin.close()
    for i in ('1','2','3','4'):
        assert (DESK/i).is_dir()
        for path in sorted((DESK/i).rglob('*')):
            if path.is_file() and path.resolve().is_relative_to(DESK.resolve()):
                yield 'Desktop/'+path.relative_to(DESK).as_posix(),'',path.read_bytes()

display=re.compile(r'(?s)(?<!\\)\\\[(.*?)(?<!\\)\\\]|(?<!\\)\$\$(.*?)(?<!\\)\$\$|\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|displaymath|eqnarray\*?)\}(.*?)\\end\{\3\}')
sources={s['path']:s for s in manual('SOURCE_MANIFEST','sources') if s['path'].split('/')[0] in ROOTS}
locs=manual('EQUATION_INDEX','locators')
catalog=manual('PAPER_CATALOG','papers')
claims=manual('CLAIM_ATLAS','claims')
indexed={l['path'] for l in locs}
texts={}
geometry={}
math_groups={}
files={}
members=[]
eqs=[]
pdf={}
groups=defaultdict(list)
def archive(path,data,level=0):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for item in z.infolist():
            if item.is_dir(): continue
            key=path+'!/'+item.filename
            row=dict(archive=path,member=item.filename,bytes=item.file_size,sha256='',status='size cap')
            members.append(row)
            if item.file_size>160*2**20 or item.file_size>max(1,item.compress_size)*500: continue
            try:
                b=z.read(item)
                row.update(sha256=sha(b),status='read')
                if key.lower().endswith('.zip'):
                    if level<12: archive(key,b,level+1)
                    else: row['status']='depth cap'
            except Exception as e: row['status']=type(e).__name__
for p,oid,b in src():
    h=sha(b)
    if p.endswith('/boundary12/data/viewer_data.json'):
        v=json.loads(b)
        geo=v['geometry']
        geometry.update(boundarySource=p,boundaryHash=h, vertices=[z['centered'] for z in geo['vertices']],panels=geo['faces'],
            edges=[{k:e[k] for k in ('id','vertices','midpoint','unit_direction','class')} for e in geo['edges']],
            fixed={a['id']:a['numeric'] for a in v['presets']}, events={})
        for name,g in v['graphs'].items():
            hull=v['hulls'][name]
            geometry['events'][name]=dict(nodes=[z['xyz'] for z in g['vertices']],edges=[e['vertices'] for e in g['edges']],
                dots={b:z['dot_id'] for z in g['vertices'] if z['event']==name for b in z['branch_labels']},
                corners=[z['xyz'] for z in hull['vertices']],faces=[f['vertices'] for f in hull['faces']],hullEdges=hull['E'])
    if p.endswith('/family_analysis/SIGNED_AND_SECTION_DATA.json'):
        faces=json.loads(b)
        geometry.update(crystalSource=p,crystalHash=h,plus=faces['F_plus'],minus=faces['F_minus_in_common_labels'])
    groups[h].append(p)
    s=sources.get(p)
    ext=Path(p).suffix.lower()
    root='/'.join(p.split('/')[:2]) if not oid else p.split('/')[0]
    match='outside R2 manifest'
    if s:
        match='identical' if h==s['sha256'] else 'revised'
    row=files[p]=dict(path=p,root=root,bytes=len(b),sha256=h,git_blob=oid,reference=match,
                       lines='',pages='',extracted_characters='',display_blocks='',title='',same_bytes_as='',issue='')
    if ext=='.zip':
        try: archive(p,b)
        except Exception as e: row['issue']=type(e).__name__
    elif ext=='.pdf':
        if h not in pdf:
            try:
                reader=PdfReader(io.BytesIO(b))
                pages=[page.extract_text() or '' for page in reader.pages]
                lines=[l.strip() for l in pages[0].splitlines() if l.strip()]
                pdf[h]=(len(pages),sum(map(len,pages)), ' '.join(lines[:2])[:145],'' if all(t.strip() for t in pages) else 'some pages without text')
            except Exception as e: pdf[h]=('','','',type(e).__name__)
        row['pages'],row['extracted_characters'],row['title'],row['issue']=pdf[h]
    elif ext in ('.md','.tex','.py','.txt','.html','.js','.jl','.rst','.csv','.json','.jsonl') or p in indexed:
        t=b.decode('utf-8-sig','replace')
        if '\ufffd' in t: row['issue']='check encoding'
        row['lines']=len(t.splitlines())
        if p in indexed: texts[p]=t.splitlines()
        if ext in ('.tex','.md'):
            heading=re.search(r'(?m)^(?:#\s+|\\title\{)(.+)',t)
            if heading: row['title']=heading[1].strip().rstrip('}')[:145]
            nl=[m.start() for m in re.finditer('\n',t)]
            row['display_blocks']=0
            scan=re.sub(r'(?m)(?<!\\)%[^\n]*',lambda m:' '*len(m[0]),t) if ext=='.tex' else t
            for m in display.finditer(scan):
                body=m[1] or m[2] or m[4] or ''
                norm=' '.join(re.sub(r'\\(?:label|tag)\{[^}]*\}','',body).split())
                if not norm or re.search(r'\\(?:section|chapter|begin\{document\})',norm): continue
                eqs.append(dict(path=p,line=1+bisect_right(nl,m.start()),end=1+bisect_right(nl,m.end()),
                                normalized_sha256=sha(norm.encode()),snippet=norm[:160]))
                row['display_blocks']+=1
                math_groups.setdefault(norm,[]).append((p,eqs[-1]['line']))
    if len(files)%500==0: print(len(files),p[:42],flush=True)
for g in groups.values():
    for p in g[1:]: files[p]['same_bytes_as']=g[0]
for row in members:
    row['standalone_match']=next(iter(groups.get(row['sha256'],[])),'')
save('inventory',list(files.values()))
save('archive_members',members)
save('displays',eqs)
manuals=[dict(path=p,reference_commit=s['reference_commit'],reference_sha256=s['sha256'],
              current_sha256=files.get(p,{}).get('sha256',''),status=files.get(p,{}).get('reference','missing')) for p,s in sources.items()]
save('editions',manuals)
def verified(p):
    return files.get(p,{}).get('reference')=='identical'
def linevalid(l):
    return verified(l['path']) and isinstance(l['line'],int) and 1<=l['line']<=len(texts.get(l['path'],[]))
checked=[]
for l in locs:
    p=l['path']
    if p.split('/')[0] not in ROOTS: continue
    line=l['line']
    ok=linevalid(l)
    checked.append(dict(path=p,line=line,id=l['id'],kind=l['locator_type'],locator=l['locator'],papers=' '.join(l['paper_ids']),
                        status='same source, line in bounds' if ok else 'check edition'))
save('locators',checked)
data=dict(pin=PIN,files=[[p,row['title'],row['reference']=='identical'] for p,row in files.items()],papers=[],claims=[],locations=[])
indices={p:i for i,p in enumerate(files)}
data['displays']=[[body,[[indices[p],ln] for p,ln in copies]] for body,copies in math_groups.items()]
assert len(geometry['edges'])==21 and len(geometry['plus'])==24
(WEB/'atlas-mesh.js').write_text('// Generated by 045_Science_Atlas/build_atlas.py from the pinned source records.\nexport const mesh='+json.dumps(geometry,separators=(',',':'))+'\n','utf-8')
for l in checked:
    if l['status'].startswith('same'):
        data['locations'].append([indices[l['path']],l['line'],l['kind'],l['locator'],l['papers'],l['id']])
for c in claims:
    refs=[[indices[l['path']],l['line']] for l in c['source_locators'] if linevalid(l)]
    if refs: data['claims'].append([c['claim_id'],c['paper_id'],c['statement'],c['premises'],refs,c.get('counterexamples_exclusions') or []])
for a in catalog:
    p=a['source_path']
    if verified(p):
        data['papers'].append([a['id'],a['title'],a['lane'],a['edition'],indices[p],a['notes']])
summary=dict(commit=PIN,roots=Counter(row['root'] for row in files.values()),files=len(files),unique_bytes=len(groups),
             duplicate_groups=sum(len(g)>1 for g in groups.values()),members=len(members),member_checks=Counter(m['status'] for m in members),
             standalone_matches=sum(bool(m['standalone_match']) for m in members),pdf_unique=len(pdf),pdf_total=sum(p.lower().endswith('.pdf') for p in files),
             pdf_pages_unique=sum(v[0] or 0 for v in pdf.values()),issues=Counter(f['issue'] for f in files.values() if f['issue']),
             editions=Counter(r['status'] for r in manuals),locators=Counter(l['kind'] for l in checked),verified_locators=len(data['locations']),
             matched_papers=len(data['papers']),linked_claims=len(data['claims']),candidate_displays=len(eqs),
             distinct_normalized_displays=len({e['normalized_sha256'] for e in eqs}))
data['summary']=summary
(WEB/'atlas-data.json').write_text(json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n','utf-8')
(HERE/'counts.json').write_text(json.dumps(summary,indent=2)+'\n','utf-8')
print(json.dumps(summary,indent=2))
