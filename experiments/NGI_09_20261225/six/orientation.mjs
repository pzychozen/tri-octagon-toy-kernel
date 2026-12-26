// Label a generic interior pose from the *ordering* of its three axis projections.
// Positive angular order is fixed by the existing oriented basis, not world north.
import {model,fixedScale} from '../../NGI_08_20261225/natural/local.mjs'
import {pose} from '../../../notebook/TriOcta_Lab/web/inner-gate.js'
export const axesAt=theta=>pose(model,fixedScale,theta).axes
export function label(axes){
 const d=axes.map(axis=>axis.reduce((s,c,i)=>s+c*model.panels[0].n[i],0))
 const [lo,m,hi]=[0,1,2].sort((i,j)=>d[i]-d[j])
 if(Math.min(d[m]-d[lo],d[hi]-d[m])<1e-10)return null
 return (m+1)%3+(d[2]>d[1]?0:3)
}
