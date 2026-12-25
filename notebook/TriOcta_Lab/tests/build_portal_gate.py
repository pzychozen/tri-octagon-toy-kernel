"""Copy only observer inputs and aggregate research records. No native run access."""
import csv, json
from pathlib import Path
import numpy as np

lab=Path(__file__).resolve().parents[1]
src=lab.parent/'042_Portal_Geometry'/'gated_pair'
def table(name):
    with (src/(name+'.csv')).open(encoding='utf8') as f:return list(csv.DictReader(f))
pairs=table('pairs')
with np.load(src/'fresh.npz') as new:
    offsets=[[float(p['A_offset']),float(p['B_offset']),int(p['A_tick0'])%4,int(p['B_tick0'])%4] for p in pairs]
    fresh=[[float(new['a'][i]),float(new['b'][i]),int(new['ca'][i]),int(new['cb'][i])] for i in range(256,768)]
def scores(name,readouts):
    return [[r['condition'],r['msg'],int(r['lag']),r['readout'],float(r['noise_sd']),
             int(r['right']),int(r['unresolved']),int(r['wrong'])] for r in table(name)
            if r['readout'] in readouts and (name=='local_scores' or float(r['noise_sd'])==0.)]
data=dict(pairs=offsets,fresh=fresh,
          local=scores('local_scores',{'standard','position','velocity','shell','oscillators','ratio','without_ratio','shuffle',
                                       'init_1e-09','init_1e-08','init_1e-07','init_1e-06'}),
          linear=scores('scores',{'B','saved_free','twin'}),
          registration=table('registration'),precision=table('precision'),tilt=table('tilt_sweep'),
          control=json.loads((src/'044_control.json').read_text()))
assert len(data['pairs'])==768 and len(fresh)==512 and len(data['registration'])==108
(lab/'web'/'portal-gate-data.json').write_text(json.dumps(data,allow_nan=False,separators=(',',':')),encoding='utf8')
print('Packed 768 original preparations, 512 fresh starts and reference scores.')
