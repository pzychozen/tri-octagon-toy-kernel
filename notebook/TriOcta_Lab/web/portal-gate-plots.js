import {geometry,wires,turn} from './cube-math.js'
import {pen,spatial} from './cube-plots.js'
import {handoff,gate} from './inner-gate.js'
import {faceFrames} from './portal-mirror.js'
import {chart,teal,blue,gold,pink,violet,ink,muted} from './harmonic-plots.js'

function dial(P,x,y,r,state,color,title,channel=null){
  const at=(angle,k)=>[x+Math.cos(angle)*r*k,y-Math.sin(angle)*r*k]
  P.line(Array.from({length:81},(_,i)=>at(Math.PI*i/40,1)),color,1,.72,[],'#0b1828')
  for(let j=0;j<12;j++)P.line([at(Math.PI*j/6,.89),at(Math.PI*j/6,1)],color,1,.6)
  if(state)for(let i=0;i<3;i++){
    if(channel!=null&&channel!==i)continue
    const a=Math.atan2(state.y[i],state.x[i]),p=at(a,channel==null?.64+.13*i:.86)
    P.line([[x,y],p],[teal,gold,violet][i],1.7)
    P.dot(p,2.6,[teal,gold,violet][i],'#0c1726',4)
  }
  P.dot([x,y],2,color)
  if(title)P.label(title,[x,y+r+15],color,11)
}
export function cubes(canvas,F,s,theta,a,b,az){
  const G=geometry(F,'contact',s,theta,.5)
  const p=gate(F,s,theta).panels[0]
  spatial(canvas,F,{az,shell:-theta/2,tilt:55,zoom:1.27,fit:'contact',page:0,outer:true,inner:true,panels:true},G,{...p,pair:handoff(F,0,theta)})
  const P=pen(canvas,false),y=P.h*.43
  if(P.w>495){
    dial(P,68,y,32,a,a?gold:muted,a?'INNER · A':'A REMOVED')
    dial(P,P.w-68,y,32,b,teal,'OUTER · B')
  }
}
export function faces(canvas,F,theta,az,view,pairs){
  const P=pen(canvas),{w,h,line,dot,label}=P,G=geometry(F,'contact',.84,theta,.5)
  const single=pairs.length===1,n=single?1:2,box=w/n
  const radius=Math.min(box*.37,(h-68)*.5)
  for(let j=0;j<n;j++){
    const layer=G.layers[j],frames=faceFrames(layer)
    const x0=box*(j+.5),y0=h*.49,tilt=view==='angle'?.72:0
    if(view==='local'&&single){
      for(const [k,frame] of frames.entries()){
        const col=k?gold:teal,cx=w*(.25+.5*k),r=Math.min(w*.185,radius*.86)
        const size=Math.hypot(...frame.local[0])
        const pts=frame.local.map(([a,b])=>{
          const [x,y]=turn([a,b,0],az-45)
          return [cx+r*x/size,y0-r*y/size]
        })
        const [dx,dy]=turn([1.14*r,0,0],az-45)
        line([[cx-dx,y0+dy],[cx+dx,y0-dy]],muted,1,.6,[3,5])
        line(pts.concat([pts[0]]),col,2,.95,[],col+'18')
        dial(P,cx,y0,Math.min(26,r*.32),pairs[0][k],col)
        for(const [i,[x,y]] of pts.entries()){
          dial(P,x,y,Math.min(14,r*.18),pairs[0][k],col,null,i)
          label(frame.ids[i],[x+(x-cx)*20/r,y+(y-y0)*20/r],ink,12)
        }
        label(k?'B  /  OUTWARD':'A  /  OUTWARD',[cx,h-14],col,11)
      }
      continue
    }
    const project=p=>{
      const [x,y,z]=turn(p,az)
      return [x0+radius*x/layer.r,y0-radius*(y*Math.cos(tilt)+z*Math.sin(tilt))/layer.r]
    }
    const xyz=layer.points.map(project)
    for(const [a,b] of wires)line([xyz[a],xyz[b]],j?gold:blue,1.25,.34)
    if(tilt)line([xyz[0],xyz[7]],muted,1,.8,[3,3])
    label(tilt?'0':'0–7',xyz[0],muted,11)
    if(tilt)label('7',xyz[7],muted,11)
    for(const [k,face] of frames.entries()){
      const col=k?gold:teal,shape=face.pts.map(project)
      line(shape.concat([shape[0]]),col,2.1,.94,[],col+'19')
      const s=pairs[j][k]
      for(const [idx,p] of shape.entries()){
        const [x,y]=p,r=Math.min(12,radius*.14)
        dial(P,x,y,r,s,col,null,idx)
        dot(p,2.4,col)
        const ang=Math.atan2(y-y0,x-x0)
        label(face.ids[idx],[x+Math.cos(ang)*(r+11),y+Math.sin(ang)*(r+11)],ink,12)
      }
    }
    if(single&&w>490){
      for(let k=0;k<2;k++){
        const x=k?w-82:82,col=k?gold:teal
        dial(P,x,y0-8,34,pairs[j][k],col,k?'B · 1 2 4':'A · 6 5 3')
      }
    }
    label(single?'OUTER   /   RECEIVERS':j?'INNER   /   RESET + READ':'OUTER   /   RETAIN',[x0,h-11],j?gold:blue,w<530?9:11)
  }
}
export function byIndex(canvas,ticks,series,i,{percent=false,lo,hi,shade=[]}={}){
  const P=pen(canvas),l=53,r=P.w-23
  chart({...P,label:(s,pos,col,size)=>{if(pos[1]!==P.h-9)P.label(s,pos,col,size)}},ticks.map((_,j)=>j),series,
    {cursor:i,marker:true,lo,hi,dots:true,percent,shade})
  ticks.forEach((v,j)=>{
    if(P.w>460||j%2===0||j===ticks.length-1)P.label(v,[l+(r-l)*j/(ticks.length-1),P.h-10],j===i?ink:muted,10)
  })
}
export function matrix(canvas,rows,chosen){
  const P=pen(canvas),{w,h,line,label,dot}=P
  const left=w<430?103:155,span=w-left-24
  const upper=Math.max(-13,Math.ceil(Math.log10(Math.max(...rows.map(x=>Math.abs(x[1]))))))
  const x=v=>left+span*Math.min(1,Math.max(0,(Math.log10(Math.max(1e-15,Math.abs(v)))+15)/(upper+15)))
  const step=(h-30)/rows.length
  for(let i=-15;i<=upper;i+=Math.ceil((upper+15)/4)){
    const p=x(10**i)
    line([[p,6],[p,h-22]],muted,1,.27)
    label('1e'+i,[p,h-10],muted,10)
  }
  for(const [i,[name,v,id]] of rows.entries()){
    const y=(i+.5)*step+6,color=id===chosen?teal:v<0?pink:blue
    label(name.slice(0,w<430?14:22),[left/2,y],id===chosen?teal:ink,Math.max(9,Math.min(11,step-1)))
    line([[left,y],[x(v),y]],color,id===chosen?5:3,.84)
    dot([x(v),y],3.6,color)
  }
}
export function scatter(canvas,rows,residue){
  const {w,h,line,dot,label,c}=pen(canvas)
  const pts=rows.filter(p=>residue<0||p.residue===residue)
  if(!pts.length){label('No preparations at this residue',[w/2,h/2],muted);return []}
  const extent=k=>[Math.min(...pts.map(p=>p[k])),Math.max(...pts.map(p=>p[k]))]
  const [a,b]=extent('h'),[d,e]=extent('v')
  const X=v=>38+(w-60)*(b===a?.5:(v-a)/(b-a)),Y=v=>h-36-(h-54)*(d===e?.5:(v-d)/(e-d))
  for(let i=0;i<6;i++){
    const x=38+(w-60)*i/5,y=h-36-(h-54)*i/5
    line([[x,15],[x,h-34]],muted,1,.18);line([[32,y],[w-18,y]],muted,1,.18)
  }
  label('v',[16,h/2],muted);label('position h',[w/2,h-13],muted,11)
  if(w>465){
    label('Δh '+(b-a).toExponential(2),[79,h-13],muted,10)
    label('Δv '+(e-d).toExponential(2),[w-73,h-13],muted,10)
  }
  return pts.map(p=>{
    const x=X(p.h),y=Y(p.v)
    c.globalAlpha=.58;dot([x,y],2.6,p.sign===1?teal:pink);c.globalAlpha=1
    return {x,y,p}
  })
}
