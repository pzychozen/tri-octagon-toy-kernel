"""035. Independent reconstruction of the phase-offset experiment and controls.
Run in Command Prompt in the torment environment. Only derived files here are written.
"""
import csv
from pathlib import Path

import matplotlib as mpl
import numpy as np
from PIL import Image

HERE = Path(__file__).resolve().parent
R, D, NU, E, T = .618, 1e-6, .08, .24476, 12000
K = np.linspace(1.5, 6, 24)
W = np.geomspace(.03, .2, 24)
k0, w0 = K[17], W[18]


def write(name, columns, rows):
    with (HERE/name).open('w', newline='', encoding='utf-8') as f:
        out = csv.writer(f)
        out.writerow(columns)
        out.writerows(rows)


def grid(kappas=K, omegas=W, e0=E):
    # Once both rounded states are identical their phase offsets stay identical.
    k, w = [x.ravel() for x in np.meshgrid(kappas, omegas, indexing='ij')]
    r = R + np.broadcast_to(np.array([[-D], [D]]), (2, k.size))
    gain = np.ones(k.size)
    at, merged, floor = [np.full(k.size,-1,dtype=int) for _ in range(3)]
    at[:]=0
    active=np.arange(k.size)
    for t in range(T):
        if active.size==0:
            break
        phase = w[active]*t + k[active]*np.tan(r-R)
        raw = r + NU*(1-r)*np.sin(e0+np.sin(phase))
        floor[active[(floor[active]<0)&(raw.min(axis=0)<0)]]=t+1
        r = np.clip(raw,0,1)
        g = np.abs(r[1]-r[0])/(2*D)
        update=g>gain[active]
        gain[active[update]]=g[update]
        at[active[update]]=t+1
        merged[active[g==0]]=t+1
        if t%32==31 or np.any(g==0):
            alive=g!=0
            active=active[alive]
            r=r[:,alive]
    return tuple(x.reshape(len(kappas),len(omegas)) for x in (gain,at,floor,merged))


def color_check(G):
    # Read only the center of each observed cell, with no interpolation or edits.
    with Image.open(HERE/'figures/refined_phase_warp_gain_map.png') as im:
        assert im.size==(737,509)
        x=61+((np.arange(.5,24)*558/24).astype(int))
        y=32+((np.arange(23.5,0,-1)*424/24).astype(int))
        pixels=np.asarray(im)[y[:,None],x[None,:],:3].astype(int)
    lut=(mpl.colormaps['viridis'](np.arange(256))[:,:3]*255).astype(int)
    dist=((pixels[:,:,None,:]-lut)**2).sum(axis=-1)
    assert np.max(dist.min(axis=-1))==0
    observed=dist.argmin(axis=-1)
    z=np.log10(G)
    estimate=np.minimum(255,np.floor(256*(z-z.min())/np.ptp(z))).astype(int)
    print('Heatmap bins (min/max normalization):',int((observed==estimate).sum()),
          'of 576. Worst bin error',np.abs(observed-estimate).max())
    return observed,estimate


def thresholds(gain,kappas):
    table=[]
    for threshold in (10,30,100):
        hit=gain>=threshold
        valid=hit.any(axis=0)
        minimum=np.where(valid,kappas[np.argmax(hit,axis=0)],np.nan)
        slope,offset=np.polyfit(np.log(W[valid]),np.log(minimum[valid]),1)
        print('Grid',len(kappas),'G >=',threshold,'columns',int(valid.sum()),
              'prefactor, exponent',np.exp(offset),slope)
        table.extend((len(kappas),threshold,w,k if ok else '') for w,k,ok in zip(W,minimum,valid))
    return table


def compare(k=k0,w=w0,d=D,e0=E,save=False):
    # Columns [-d, 0, +d]. The reference sees the unperturbed offset clock.
    # Shared gets exactly that phase sample for both trajectories at every step.
    initial=R+np.array([-d,0,d])
    offset,shared,external,rate=[initial.copy() for _ in range(4)]
    phi=np.zeros(3)
    aligned=initial.copy()
    aligned_phase=k*np.tan(aligned-R)
    aligned_max=1.
    tangent=1.
    history=[]
    first_floor=None
    for t in range(T+1):
        phase=w*t+k*np.tan(offset-R)
        gap=k*(np.tan(offset[2]-R)-np.tan(offset[0]-R))
        gains=[abs(x[2]-x[0])/(2*d) if t else 1. for x in (offset,shared,external,rate)]
        if t==T:
            history.append((t,*offset,*gains,phase[1],gap,tangent,np.nan))
            break
        def move(x,p):
            return x+NU*(1-x)*np.sin(e0+np.sin(p))
        raw=move(offset,phase)
        if first_floor is None and np.any(raw<0):
            first_floor=t+1
        new=np.clip(raw,0,1)
        tick=w+k*(np.tan(new[1]-R)-np.tan(offset[1]-R))
        history.append((t,*offset,*gains,phase[1],gap,tangent,tick))
        val=e0+np.sin(phase[1])
        deriv=1-NU*np.sin(val)+NU*(1-offset[1])*np.cos(val)*np.cos(phase[1])*k/np.cos(offset[1]-R)**2
        tangent=tangent*deriv if 0<raw[1]<1 else 0.
        shared=np.clip(move(shared,phase[1]),0,1)
        external=np.clip(move(external,w*t),0,1)
        # Eq. 29 test with a unit step, common initial phase and simultaneous updates.
        phi,rate=phi+w+k*np.tan(rate-R), np.clip(move(rate,phi),0,1)
        aligned_phase,aligned=aligned_phase+w+k*np.tan(aligned-R),np.clip(move(aligned,aligned_phase),0,1)
        aligned_max=max(aligned_max,abs(aligned[2]-aligned[0])/(2*d))
        offset=new
        if not save and first_floor is not None and gains[0]==0:
            break
    values=np.array(history)
    if save:
        write('burst.csv',['step','rho_low','rho_reference','rho_high','gain_offset','gain_shared','gain_external',
                           'gain_accumulated','reference_phase','phase_high_minus_low','signed_derivative','next_tick'],
              values[:121])
        for i,name in enumerate(('offset','shared','external','accumulated'),4):
            t=values[:,i].argmax()
            print(name,'peak',values[t,i],'at',t)
        print('Max |phase gap|:',abs(values[:,9]).max(),'at',abs(values[:,9]).argmax())
        print('Accumulated with matched initial phases:',aligned_max)
        print('First floor',first_floor,'first equal',np.where(values[:,4]==0)[0][0],
              'first negative tick starts at',np.where(values[:,11]<0)[0][0])
        print('Gain at 72, offset vs shared vs derivative:',values[72,[4,5,10]])
        assert np.max(values[:,5])<=1/(1-R+d)+1e-8
        assert np.all(values[102:,4]==0)
    return values


if __name__=='__main__':
    G,peaks,floors,merges=grid()
    i,j=np.unravel_index(G.argmax(),G.shape)
    assert (i,j)==(17,18)
    print('Peak',G[i,j],K[i],W[j],peaks[i,j], 'floor',floors[i,j], 'merge',merges[i,j])
    print('Peak by step',peaks.max(),'cells G>=100', (G>=100).sum(),
          'pre-floor high gain', ((G>=100)&((peaks<floors)|(floors<0))).sum())
    print('Same frequency:',[(K[h],G[h,j]) for h in (i-1,i,i+1,23)])
    observed,estimated=color_check(G)
    write('gain_grid.csv',['kappa','omega','gain','peak_step','first_lower_clip','first_equal',
                           'source_color_index','calculated_color_index'],
          ((K[i],W[j],G[i,j],peaks[i,j],floors[i,j],merges[i,j],observed[i,j],estimated[i,j])
           for i,j in np.ndindex(G.shape)))
    table=thresholds(G,K)
    linear=grid(omegas=np.linspace(.03,.2,24))[0]
    print('Linear frequency comparison')
    color_check(linear)
    for factor in (4,16,64):
        dense=np.linspace(1.5,6,23*factor+1)
        test,at,clips,merges_dense=grid(kappas=dense)
        i,j=np.unravel_index(test.argmax(),test.shape)
        print('Refined peak',test[i,j],dense[i],W[j],i,j,'at',at[i,j],'floor',clips[i,j],'merge',merges_dense[i,j])
        if factor==16:
            write('refined_scan.csv',['kappa','omega','gain','peak_step','first_lower_clip','first_equal'],
                  ((dense[i],W[j],test[i,j],at[i,j],clips[i,j],merges_dense[i,j]) for i,j in np.ndindex(test.shape)))
        table+=thresholds(test,dense)
    write('boundaries.csv',['kappa_count','threshold','omega','first_kappa'],table)
    result=compare(save=True)
    assert abs(result[72,4]-G.max())<1e-6
    checks=[('inferred',k0,w0,D,E),('rounded caption',4.83,.132,D,E),
            ('from radial C',k0,w0,D,np.arccos(.3706145/(1-R))),
            ('older 004 value',k0,w0,D,.244729)]
    checks.extend(('delta check',k0,w0,d,E) for d in (1e-4,1e-5,1e-7,1e-8))
    rows=[]
    for name,k,w,d,e in checks:
        res=compare(k,w,d,e)
        t=res[:,4].argmax()
        rows.append((name,k,w,d,e,res[t,4],t,res[t,10]))
    write('sensitivity.csv',['case','kappa','omega','delta','E0','peak_gain','peak_step','derivative_at_peak'],rows)
