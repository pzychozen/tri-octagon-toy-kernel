// Research 043 • Paper I unmarked star/path spaces and Paper II open box.
import {I,V,parity,links,triangles} from './cube-math.js'

const bit=n=>1<<n
function span(words){
  const space=new Set([0])
  for(const w of words)if(!space.has(w))for(const x of [...space])space.add(x^w)
  return space
}
const star=span(V.map(v=>bit(v)|bit(v^1)|bit(v^2)|bit(v^4)))
const cache=new Map()
export function code(h){
  if(cache.has(h))return cache.get(h)
  const paths=[]
  for(const v of V)for(const i of I){
    const j=(i+(h===parity(v)?1:2))%3,k=3-i-j
    paths.push(bit(v)|bit(v^bit(i))|bit(v^7^bit(k))|bit(v^7))
  }
  const words=new Set()
  for(const c of span(paths))for(const a of star)for(const b of star)
    words.add((a^c)|((b^c)<<8)|((a^b^c)<<16))
  cache.set(h,words)
  return words
}
export function transform(action,q){
  const axis=action==='turn'?[1,2,0]:[2,1,0], v=q&7
  const w=action==='swap'?v:I.reduce((w,i)=>w|(((v>>i)&1)<<axis[i]),0)
  return axis[q>>3]*8+w
}
export function compare(action,hand=1){
  const map=Array.from({length:24},(_,q)=>transform(action,q))
  function image(edges){
    return edges.map(([a,b])=>{
      const i=map[a],j=map[b]
      return {a,b,i,j,kept:edges.some(([x,y])=>x===i&&y===j||x===j&&y===i)}
    })
  }
  const starts=image(triangles), pairs=image(links)
  let plus=0,minus=0
  const positive=code(1),negative=code(-1)
  for(const w of code(hand)){
    let moved=0
    for(let i=0;i<24;i++)if(w&bit(i))moved|=bit(map[i])
    if(positive.has(moved))plus++
    if(negative.has(moved))minus++
  }
  return {action,hand,plus,minus,map,starts,pairs,
    preserved:[starts,pairs].map(rows=>rows.filter(x=>x.kept).length)}
}

const slot=i=>1n<<BigInt(i)
const external=[],seams=[]
for(const cell of V)for(const j of I)for(const v of V){
  const x=slot(24*cell+8*j+v)
  if((cell^v)&bit(j)){
    if(v&bit(j))seams.push(x|slot(24*(cell^bit(j))+8*j+(v^bit(j))))
  }else external.push(x)
}
export const exterior=external.reduce((a,b)=>a|b)
export function reconnect(word,u){
  if(u<0)return word
  for(const j of I){
    const v=u^bit(j), a=8*j+v,b=8*j+(v^7)
    if(((word>>a)^(word>>b))&1)word^=bit(a)|bit(b)
  }
  return word
}
function echelon(rows,limit=Infinity){
  const piv=new Map()
  for(let x of rows){
    while(x){
      const i=x.toString(2).length-1
      if(!piv.has(i)){piv.set(i,x);break}
      x^=piv.get(i)
    }
    if(piv.size===limit)break
  }
  return piv
}
function nullspace(piv){
  // Highest set bit is the pivot, so back-substitution proceeds from low to high.
  const basis=[]
  for(let i=0;i<192;i++)if(!piv.has(i)){
    let x=slot(i)
    for(let j=i+1;j<192;j++)if(piv.has(j)){
      let rhs=x&piv.get(j),odd=false
      while(rhs){odd=!odd;rhs&=rhs-1n}
      if(odd)x|=slot(j)
    }
    basis.push(x)
  }
  return basis
}
const local=new Map()
function checks(hand,u){
  const key=hand+'/'+u
  if(!local.has(key)){
    // Both local codes are self-dual, so an independent basis is a parity check.
    const generators=echelon([...code(hand)].map(w=>BigInt(reconnect(w,u))),12)
    local.set(key,[...generators.values()])
  }
  return local.get(key)
}
export function box(signs,diagonals,witness=true){
  const rows=seams.concat(V.flatMap(i=>checks((signs>>i)&1?-1:1,diagonals[i])
    .map(w=>w<<BigInt(24*i))))
  const piv=echelon(rows), fixed=echelon(rows.concat(external))
  const total=192-piv.size,hidden=192-fixed.size
  const result={total,hidden,boundary:total-hidden,completions:2**hidden}
  if(witness){
    result.hiddenBasis=nullspace(fixed)
    result.visibleBasis=nullspace(piv).map(x=>x&exterior)
  }
  return result
}
export function boundaryPair(signs,diagonals){
  const normal=box(signs,V.map(()=>-1)),changed=box(signs,diagonals)
  const unionRank=echelon([...normal.visibleBasis,...changed.visibleBasis]).size
  return {normal,changed,shared:normal.boundary+changed.boundary-unionRank}
}
export function pattern(basis,index){
  const word=basis.reduce((x,b,i)=>index&bit(i)?x^b:x,0n)
  return V.map(i=>Number((word>>BigInt(24*i))&0xffffffn))
}
