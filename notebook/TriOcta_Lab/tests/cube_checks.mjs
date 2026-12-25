import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {I,V,frame,geometry,arc,flags,parity,wires,links,tetra,ratio,eased,phaseFor} from '../web/cube-math.js'
import {code,compare,box,exterior,boundaryPair,pattern,reconnect} from '../web/cube-codes.js'

const ref=JSON.parse(readFileSync(new URL('../../043_Monster_Cube/geometry.json',import.meta.url)))
const port=process.argv[2]
assert(!port||/^\d+$/.test(port))
const mesh=port?(await (await fetch('http://127.0.0.1:'+port+'/api/init')).json()).mesh:{vertices:ref.shell,faces:ref.faces}
assert.deepEqual(mesh.faces,ref.faces)
const maxMeshDiff=Math.max(...mesh.vertices.flat().map((x,i)=>Math.abs(x-ref.shell.flat()[i])))
assert(maxMeshDiff<1e-14)
console.log('Mesh',port?'live':'notebook','max coordinate difference',maxMeshDiff)
const F=frame(mesh)
const near=(a,b,tol=1e-12)=>assert(Math.abs(a-b)<tol,a+' vs '+b)
const dist=(a,b)=>Math.hypot(...a.map((x,i)=>x-b[i]))
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)
for(let a=-360;a<=360;a++)near(eased(phaseFor(a)),a)
for(const a of [0,30,60,90,120,360])near(eased(a),a)
assert.deepEqual(flags.map(f=>Object.values(f)),ref.flags)
assert.equal(wires.length,12)
assert.equal(tetra.length,12)
assert.equal(links.length,12)
const base=geometry(F,'nested',.84,0)
near(base.innerGap,.84*F.d*(1-2*Math.sqrt(2)/3))
for(const i of V)near(dist(base.layers[0].points[i],ref.Q[i].map(x=>x*F.d*.84)),0)
for(const fit of ['square','contact','paired','nested']){
  const {layers}=geometry(F,fit,.78,0)
  for(const l of layers){
    if(fit==='square'){
      near(dist(l.points[0],l.points[1]),l.w*Math.sqrt(2/3))
      near(Math.hypot(...l.points[0].slice(0,2)),l.w/Math.sqrt(3))
    }
    for(const f of flags){
      near(dist(arc(l,f,0),l.points[f.v]),0)
      near(dist(arc(l,f,1),l.points[f.end]),0)
      near(Math.hypot(...arc(l,f,.41)),l.r)
      assert.equal(flags[f.rev].rev,f.id)
    }
  }
}
let count=0,min=Infinity,max=0,arcMin=Infinity,arcMax=0
for(const s of [.5,.78,.84,.99])for(const share of [0,.5,1])for(let i=0;i<=3600;i++){
  const t=i/10,{layers,gain}=geometry(F,'contact',s,t,share)
  near(gain,ratio(t+60))
  near(layers[1].r,s*layers[0].r)
  near(layers[1].w,s*layers[0].w)
  for(const l of layers)for(const j of I){
    const c=l.checks[j], n=ref.N[j]
    max=Math.max(max,Math.abs(c.excess))
    min=Math.min(min,c.margin/l.w)
    arcMin=Math.min(arcMin,c.arcExcess/l.w)
    arcMax=Math.max(arcMax,c.arcExcess/l.w)
    assert.equal(c.ids.length,i%600===300?2:1)
    assert(c.margin>0&&c.arcExcess>0)
    assert.equal(c.crossings.length,0)
    for(const cut of c.cuts){
      near(dot(cut.p,n),l.w*F.d)
      near(Math.hypot(...cut.p),l.r)
      assert(cut.inset>0)
    }
    assert.equal(c.cuts.length,l.checks[0].cuts.length)
    assert.equal(c.cuts.length,i%600===300?0:i%600===0?2:3)
    for(const v of c.ids){
      const p=l.points[v]
      near(dot(p,n),l.w*F.d)
      assert(Math.abs(n[0]*p[1]-n[1]*p[0])<=l.w/6+1e-12)
      assert(Math.abs(p[2])<=l.w*Math.SQRT2/12+1e-12)
    }
    if(i%600===0)assert.equal(parity(c.ids[0]),(-1)**(i/600))
    if(i%600===300)assert(wires.some(([a,b])=>c.ids.includes(a)&&c.ids.includes(b)))
    count++
  }
}
for(const [t,ids] of [[0,[[6],[5],[3]]],[30,[[2,6],[4,5],[1,3]]],[60,[[2],[4],[1]]],[120,[[3],[6],[5]]]]){
  const l=geometry(F,'contact',.84,t).layers[0]
  assert.deepEqual(l.checks.map(c=>c.ids),ids)
  for(const j of I){
    const m=Math.max(...flags.flatMap(f=>Array.from({length:101},(_,i)=>dot(ref.N[j],arc(l,f,i/100)))))
    near(m-F.d,l.checks[j].arcExcess,2e-5)
  }
}
console.log({count,min,max,arcMin,arcMax})
for(const h of [1,-1]){
  const counts={}
  for(const w of code(h)){
    const k=w.toString(2).split('1').length-1
    counts[k]=(counts[k]||0)+1
  }
  assert.deepEqual(counts,{0:1,8:759,12:2576,16:759,24:1})
  for(const action of ['swap','turn','mirror']){
    const x=compare(action,h)
    assert.deepEqual(x.preserved,[24,action==='turn'?12:0])
    assert.deepEqual([x.plus,x.minus],(action==='mirror'?-h:h)>0?[4096,1024]:[1024,4096])
  }
}
for(const u of [-1,0,1,2,3])for(let mask=0;mask<256;mask++){
  const a=box(mask,V.map(()=>u),false)
  assert.deepEqual([a.total,a.hidden,a.boundary],u<0?[49,1,48]:[53,5,48])
}
for(const mask of [0,1,13,77,255])for(const diags of [V.map(()=>0),V.map(i=>i%4),[0,1,3,2,1,1,2,3]]){
  const {normal,changed,shared}=boundaryPair(mask,diags)
  if(mask===0&&diags.every(u=>u===0))assert.equal(shared,42)
  for(const b of [normal,changed]){
    assert(shared<=b.boundary)
    assert.equal(b.hiddenBasis.length,b.hidden)
    for(const x of b.hiddenBasis)assert.equal(x&exterior,0n)
    const seen=new Set()
    for(let index=0;index<b.completions;index++){
      const words=pattern(b.hiddenBasis,index)
      seen.add(words.join())
      for(const i of V){
        assert(code(mask>>i&1?-1:1).has(b===normal?words[i]:reconnect(words[i],diags[i])))
        for(const j of I)for(const v of V){
          const a=words[i]>>(8*j+v)&1
          if((i^v)&(1<<j))assert.equal(a,words[i^(1<<j)]>>(8*j+(v^(1<<j)))&1)
          else assert.equal(a,0)
        }
      }
    }
    assert.equal(seen.size,b.completions)
  }
  if(mask===0)console.log('diagonals',diags.join(''),'boundary intersection',shared,'hidden',changed.hidden)
}
console.log('Cube geometry, directed arcs, both hands, box constraints and zero-exterior witnesses passed.')
