"""Build a stand-alone observer with only the aggregate tables. No simulation at view time."""
from model import *
def table(name):
    with (DIR/(name+'.csv')).open() as f:return list(csv.DictReader(f))
def rows(name,cols):
    cols=cols.split()
    return [{k:q[k] for k in cols} for q in table(name)]
local=rows('local_scores','condition msg lag readout noise_sd accuracy lo hi right unresolved wrong')
late=rows('registration','condition msg tilt clock preparation_sd accuracy')
gap=rows('separations','condition msg lag field median_abs')
angles=[]
with np.load('arrangements.npz') as r:
    for key in ['HZ','IZ','ZZ']:
        for a in [-.6,-.3,-.1,0,.1,.3,.6]:
            p=r[key+'_angle'+str(a)+'_256'][:,5]
            angles.append(dict(key=key,angle=a,median=np.median(p),low=np.min(p),high=np.max(p)))
save('tilt_sweep',angles)
data=dict(scores=local,late=late,angles=angles,gaps=[q for q in gap if q['field'] in ('h','v','norm')])
text=(DIR/'viewer.template').read_text(encoding='utf8').replace('/*DATA*/',json.dumps(data,separators=(',',':')))
(DIR/'viewer.html').write_text(text,encoding='utf8')
