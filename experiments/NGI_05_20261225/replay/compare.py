"""Verify Handoff 05 as data and rerun the independent calculation.

No code in the package or the Lab is executed. Python 3.11 standard library,
Node 24 and a Git checkout with the pinned tree are required. This optional
comparison also requires the original external handoff ZIP and HTML viewer.
"""
import argparse
import csv
import hashlib
import io
import json
import math
from pathlib import Path
import re
from statistics import median
import subprocess
import zipfile


HERE = Path(__file__).resolve().parent
PIN = 'fe00eb9935ff9995c86b73e4d09910d87ce40cc9'
EXPECTED = 'cd3c2aa77778fbc441025196af1f814c0fb9954ccd6a7de14aa1a48bb6d57d34'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(test, label):
    if not test:
        raise ValueError(label)


def read_package(source, html):
    """No extraction. Validate every subtree covered by a manifest, including the manifest names."""
    archive = source.read_bytes()
    fingerprint = digest(archive)
    require(fingerprint == EXPECTED, 'Unexpected Handoff 05 archive')
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        files = {name: z.read(name) for name in z.namelist()}
        require(len(files) == len(z.namelist()), 'Duplicate entries')
    counts = {}
    for name, data in files.items():
        if not name.endswith('SHA256SUMS.txt'):
            continue
        prefix = name.removesuffix('SHA256SUMS.txt')
        checked = set()
        for line in data.decode('utf-8-sig').splitlines():
            expected, fname = line.split('  ', 1)
            path = prefix + fname
            require(path not in checked and digest(files[path]) == expected, path)
            checked.add(path)
        require(checked == {f for f in files if f.startswith(prefix) and f != name}, name)
        counts[name] = len(checked)
    require('SHA256SUMS.txt' in counts and len(counts) == 5, 'Missing manifest')
    standalone = html.read_bytes()
    require(files['adapt/Clock_alignment.html'] == standalone, 'Viewer bytes differ')
    viewer = json.loads(re.search(r'^const data=(\{.*\});\s*$', standalone.decode(), re.M).group(1))
    return files, viewer, dict(zip_sha256=fingerprint, archive_members=len(files),
                               manifests=counts, identical_viewer_sha256=digest(standalone))


def write_csv(name, header, data):
    with (HERE / name).open('w', encoding='utf8', newline='') as handle:
        writer = csv.writer(handle, lineterminator='\n')
        writer.writerow(header)
        writer.writerows(data)


def rerun(repo):
    geometry = subprocess.check_output(['git', '-C', str(repo), 'show',
                                        PIN + ':notebook/043_Monster_Cube/geometry.json'])
    run = subprocess.run(['node', str(HERE / 'simulate.mjs')], input=geometry,
                         stdout=subprocess.PIPE, check=True)
    info = dict(geometry_sha256=digest(geometry), lab_commit=PIN,
                simulator_sha256=digest((HERE / 'simulate.mjs').read_bytes()),
                node=subprocess.check_output(['node', '--version'], text=True).strip())
    return json.loads(run.stdout), info


# Numeric tolerances are restricted to diagnostic fields. Scores, row keys
# and decisions are compared exactly. Near a rigid map, the archived formula
# for aspect loses roughly sqrt(machine epsilon) to cancellation.
FLOAT = {
    'search': {2, 3, 4, 9, 10},
    'seeds': {3, 4, 5, 6, 7},
    'local': set(range(4, 11)),
    'cases': {10, 11},
    'holdout': {2, 11, 12, 13, 14},
    'stream': {7},
    'sequences': {3, 4},
}


def evaluate(files, viewer, data):
    result = {}
    columns = {}
    discrepancies = []
    for table, floating in FLOAT.items():
        raw = files[f'adapt/{table}.csv'].decode('utf-8-sig')
        header, *recorded = csv.reader(io.StringIO(raw))
        columns[table] = header
        require(len(data[table]) == len(recorded), table + ' length')
        largest = {}
        for line, (expected, simulated) in enumerate(zip(recorded, data[table]), start=2):
            require(len(expected) == len(header), (table, line, 'recorded width'))
            require(len(simulated) == len(header) + (7 if table == 'search' else 0),
                    (table, line, 'replay width'))
            for index, key in enumerate(header):
                old, new = expected[index], simulated[index]
                if index in floating:
                    err = abs(float(old) - new)
                    largest[key] = max(largest.get(key, 0), err)
                    tol = (4e-8 if abs(new - 1) < 1e-7 else 1e-8) if 'aspect' in key else 1e-10
                    same = math.isfinite(err) and err <= tol
                elif isinstance(new, str):
                    same = old == new
                elif new is None:
                    same = old == 'Infinity'
                else:
                    same = float(old) == new
                if not same:
                    discrepancies.append([table, line, key, old, new])
        result[table] = {'rows': len(recorded), 'max_absolute_errors': largest}

    # Read actual costs back through a second selector using only the
    # shuffled or unshuffled score vector, independent of the angle column.
    counts = {}
    for row in data['search']:
        name, n, step, p, q, keep, base, chosen, shown, angle, aspect = row[:11]
        actual, pay = row[11:18], row[18:]
        live = [k for k, score in enumerate(pay) if score is not None]
        first = min(live, key=lambda k: (pay[k], k))
        require(keep == first and chosen == actual[keep] and shown == pay[keep] and base == actual[0],
                ('decision', name, n))
        require(sorted(actual, key=str) == sorted(pay, key=str), 'shuffled costs')
        if name != 'shuffle':
            require(actual == pay, ('unexpected shuffled condition', name))
        info = counts.setdefault(name, dict(scored_candidates=0, stayed=[], changed=[], tied_incumbent=[]))
        info['scored_candidates'] += len(live)
        info['changed' if keep else 'stayed'].append(n)
        if pay[0] == shown and pay.count(shown) > 1:
            info['tied_incumbent'].append(n)
    runs = json.loads(files['adapt/shapes.json'])
    setting_error = 0.
    for run in runs['runs']:
        for attribute in ['basis', 'inputs']:
            ref = run[attribute]
            v = data['runs'][run['key']][attribute]
            for pair1, pair2 in zip(ref, v, strict=True):
                setting_error = max(setting_error, math.dist(pair1, pair2))
    for j, M in enumerate(runs['local']):
        row = data['local'][12*j+11]
        require(row[0] == j and row[2] == 12, ('local setting', j))
        setting_error = max(setting_error, math.dist(M[0]+M[1], row[7:]))
    require(setting_error < 1e-10, ('shape mismatch', setting_error))
    require(len(runs['runs']) == len(counts) == 8 and len(runs['local']) == 128, 'setting count')

    # Viewer has seven traces. "same" is in the data files alone.
    require(set(viewer) == set(counts)-{'same'}, 'unexpected viewer selection')
    tests = {row[0]: row for row in data['holdout']}
    for name, view in viewer.items():
        baseline = name+'_raw' if name.startswith('new_') else 'original'
        require([view['final'], view['fixed'], view['hold']] ==
                [tests[name][8], tests[baseline][8], tests[name][1]], ('viewer totals', name))
        rows = [row for row in data['search'] if row[0] == name]
        for s, row in zip(view['steps'], rows, strict=True):
            require(s['choice'] == row[5] and s['cost'] == row[11:18], ('viewer choice', name))
            require(math.dist([s['p'],s['q']],row[3:5]) < 1e-10 and
                    abs(s['cut']-row[9]) < 1e-10 and abs(s['stretch']-row[10]) < 4e-8,
                    ('viewer geometry', name))
    repeated = {key: [r[7] for r in data['seeds'] if r[2] == key] for key in ['feedback','shuffled']}
    out = dict(rows=result, decisions=counts, viewer_rows=sum(len(v['steps']) for v in viewer.values()),
               max_saved_setting_distance=setting_error, discrepancies=len(discrepancies),
               diagnostics=data['diagnostics'], median_miss_deg={k: median(v) for k,v in repeated.items()},
               worst_feedback_miss_deg=max(repeated['feedback']))
    write_csv('differences.csv', ['file','line','field','archive','replay'],discrepancies)
    write_csv('decisions.csv', columns['search']+[f'paid{i}' for i in range(7)], data['search'])
    write_csv('misses.csv', columns['cases']+
              ['edited_before','cosine','reflected','predicted_other'],data['failures'])
    for name in ['holdout', 'seeds', 'stream']:
        write_csv(name+'.csv', columns[name], data[name])
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True, help='Original NGI_Codex_Handoff_05.zip')
    parser.add_argument('--viewer', type=Path, required=True, help='Original Clock_alignment.html')
    parser.add_argument('--repo', type=Path, default=HERE.parents[2])
    args = parser.parse_args()
    files, viewer, archive = read_package(args.archive, args.viewer)
    data, provenance = rerun(args.repo)
    report = evaluate(files,viewer,data)
    (HERE/'audit.json').write_text(json.dumps({**archive, **provenance, **report},indent=2,
                                              ensure_ascii=False,allow_nan=False)+'\n',
                                   encoding='utf8',newline='\n')
    print('SHA-256 checks',sum(archive['manifests'].values()),'across',len(archive['manifests']),
          'manifests. Standalone viewer identical.')
    for table, info in report['rows'].items():
        print(table,info['rows'],'rows, max absolute errors',info['max_absolute_errors'])
    print('Detector and search checks',report['diagnostics'])
    print('Replayed cases outside tolerance',report['discrepancies'])
    require(report['diagnostics']['scored'] == report['diagnostics']['firstTwo512'],
            'unexpected initial correction count')
    require(report['discrepancies'] == 0,'see differences.csv')


if __name__ == '__main__':
    main()
