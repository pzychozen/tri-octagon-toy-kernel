import {I,V,rad,add,mul,turn,parity,flags,arc,wires,tetra,links,triangles,sizes} from './cube-math.js'

const blue='#54bcff',orange='#ffa75a',mint='#65efd8',ice='#e6f4ff',dim='#91adc8',pink='#ff7798'
const channels=[mint,orange,'#b4a3ff']
export function pen(canvas,clear=true){
  const {width:w,height:h}=canvas.getBoundingClientRect(),scale=Math.min(devicePixelRatio||1,2)
  const c=canvas.getContext('2d')
  if(canvas.width!==Math.round(w*scale)||canvas.height!==Math.round(h*scale)){
    canvas.width=Math.round(w*scale);canvas.height=Math.round(h*scale)
  }
  c.setTransform(scale,0,0,scale,0,0)
  if(clear)c.clearRect(0,0,w,h)
  c.lineJoin=c.lineCap='round'
  function line(points,color,width=1,alpha=1,dash=[],fill=''){
    c.globalAlpha=alpha;c.strokeStyle=color;c.lineWidth=width;c.setLineDash(dash)
    c.beginPath();for(const [x,y] of points)c.lineTo(x,y)
    if(fill){c.fillStyle=fill;c.closePath();c.fill()}
    c.stroke();c.globalAlpha=1
  }
  function dot([x,y],r,color,border='',glow=0){
    c.fillStyle=color;c.shadowColor=color;c.shadowBlur=glow
    c.beginPath();c.arc(x,y,r,0,Math.PI*2);c.fill();c.shadowBlur=0
    if(border){c.strokeStyle=border;c.setLineDash([]);c.lineWidth=1.4;c.stroke()}
  }
  function label(str,[x,y],color=dim,size=12){
    c.fillStyle=color;c.textAlign='center';c.textBaseline='middle'
    c.font='500 '+size+'px Consolas,monospace'
    c.lineWidth=3;c.strokeStyle='#091523';c.setLineDash([]);c.strokeText(str,x,y);c.fillText(str,x,y)
  }
  return {w,h,c,line,dot,label}
}
const samples=(n,fn)=>Array.from({length:n+1},(_,i)=>fn(i/n))
const lerp=(a,b,t)=>add(mul(a,1-t),mul(b,t))
export function spatial(canvas,F,S,G,crossLayer=null){
  const {w,h,line,dot,label}=pen(canvas)
  const angle=S.az+S.shell,tilt=S.tilt*rad
  const scale=Math.min(w,h)*S.zoom/(1.35+(S.fit==='square'?.28:.22)*Math.min(1,Math.abs(Math.sin(tilt))*2))
  const axes=S.page===1, hits=[]
  const project=p=>{
    const [x,y,z]=turn(p,angle)
    return [w/2+scale*x,h/2-scale*(y*Math.cos(tilt)+z*Math.sin(tilt)),z*Math.cos(tilt)-y*Math.sin(tilt)]
  }
  const ring=(r,z=0)=>samples(120,t=>project([r*Math.cos(2*Math.PI*t),r*Math.sin(2*Math.PI*t),z]))
  const rim=G.layers[0].w/Math.sqrt(3)
  if(S.panels){
    line(ring(rim),S.fit==='square'||S.guides?'#eb526e':'#51829c',1.2,S.fit==='square'||S.guides?.85:.35)
    for(let i=0;i<120;i++){
      const v=turn([rim,0,0],3*i)
      line([project(mul(v,1.012)),project(mul(v,i%10?1.025:1.05))],dim,1,i%10?.27:.7)
    }
    line([project([0,0,-.64]),project([0,0,.64])],dim,1,.6,[3,6])
  }
  for(const n of [1,0]){
    if(n?!S.inner:!S.outer)continue
    const l=G.layers[n],color=n?orange:blue
    if(S.panels){
      for(const [j,panel] of F.panels.entries()){
        const edge=panel.pts.map(a=>project(mul(a,l.w)))
        const tint=n?'#edac70':'#69dccc'
        line(edge.concat([edge[0]]),tint,n?1:1.35,axes?.21:n?.5:.72,[],tint+'12')
        if(!n&&!axes){
          const center=mul(panel.n,F.d*l.w)
          line([project([0,0,0]),project(center)],dim,1,.3,[3,6])
          if(S.labels)label('N'+j,project(mul(center,1.17)),dim,11)
          for(const p of edge)dot(p,1.9,tint)
        }
      }
    }
    if(S.guides&&S.fit!=='square'){
      const square=[[1,1],[-1,1],[-1,-1],[1,-1],[1,1]]
      line(square.map(([x,y])=>project(turn(mul([x,y,0],l.w/Math.sqrt(6)),-60))),color,2,.85)
    }
    if(S.fit==='square'&&n&&S.panels)line(ring(l.w/Math.sqrt(3)),orange,1,.45,[3,5])
  }
  for(const n of [1,0]){
    if(n?!S.inner:!S.outer)continue
    const l=G.layers[n],color=n?orange:blue, pts=l.points.map(project)
    const focus=!n||!S.outer
    const tags=l.checks.flatMap(c=>c.margin>=0?c.ids:[])
    if(S.sphere)line(samples(120,t=>[w/2+scale*l.r*Math.cos(2*Math.PI*t),h/2+scale*l.r*Math.sin(2*Math.PI*t)]),color,1,.6,[4,5])
    if(S.dual){
      for(const [a,b] of tetra)line([pts[a],pts[b]],parity(a)>0?mint:pink,1.45,focus?.78:.37,[5,3])
    }
    const depth=([a,b])=>pts[a][2]+pts[b][2]
    for(const e of [...wires].sort((a,b)=>depth(a)-depth(b))){
      const [a,b]=e,back=depth(e)<-1e-8
      const contact=l.checks.some(c=>c.ids.includes(a)&&c.ids.includes(b))
      line([pts[a],pts[b]],contact?mint:color,contact?4:n?1.9:2.25,axes?.35:back?.58:1,back?[5,3]:[])
    }
    if((axes||S.arcs)&&focus){
      const picked=flags[S.flag]
      for(const f of [...flags].sort((a,b)=>Number([picked.id,picked.rev].includes(a.id))-Number([picked.id,picked.rev].includes(b.id)))){
        const active=axes&&(f.id===picked.id||f.id===picked.rev)
        const points=samples(48,t=>arc(l,f,t)),curve=points.map(project)
        const ink=axes?(active?f.id===picked.id?mint:orange:channels[f.j]):'#a3a8ff'
        line(curve,ink,active?3.4:1.6,active?1:curve[24][2]<0?.32:.72)
        // In contact mode all circle/plane cuts lie inside the finite octagon.
        // Use the analytic circle cut points, independent of the display tessellation.
        if(S.fit==='contact'&&S.panels){
          const outside=([x,y,z])=>F.panels.some(({n,dist})=>n[0]*x+n[1]*y+n[2]*z>dist*l.w+1e-10)
          for(let i=1;i<curve.length;i++)if(outside(lerp(points[i-1],points[i],.5)))
            line([curve[i-1],curve[i]],pink,active?3.5:2.2)
          for(const check of l.checks)for(const cut of check.cuts){
            if(cut.flag===f.id)dot(project(cut.p),2.8,pink,'#331d36',4)
          }
        }
        if(axes){
          curve.forEach(([x,y,z])=>hits.push({x,y,z,id:f.id}))
          const [x,y]=curve[27],dx=x-curve[22][0],dy=y-curve[22][1]
          const length=Math.hypot(dx,dy),u=dx/length,v=dy/length
          if(length>1&&(active||curve[27][2]>0)){
            const r=active?9:4
            line([[x-r*u-r*.5*v,y-r*v+r*.5*u],[x,y],[x-r*u+r*.5*v,y-r*v-r*.5*u]],ink,active?2.6:1.4)
          }
        }
      }
    }
    const grouped=[]
    for(const v of V){
      const p=pts[v],hit=tags.includes(v)
      if(hit){dot(p,7,'#69ffde44','',12);dot(p,4,mint,'#062f32',9)}
      else dot(p,focus?3.3:2.6,color,'#0d2235',focus?4:0)
      if(S.labels&&focus){
        const group=grouped.find(g=>Math.hypot(g.p[0]-p[0],g.p[1]-p[1])<5)
        if(group)group.ids.push(v)
        else grouped.push({p,ids:[v]})
      }
    }
    for(const {p:[x,y],ids} of grouped){
      const a=Math.hypot(y-h/2,x-w/2)<3?-Math.PI/2:Math.atan2(y-h/2,x-w/2)
      label(ids.join('/'),[x+16*Math.cos(a),y+15*Math.sin(a)],ids.some(v=>tags.includes(v))?mint:ice,13)
    }
  }
  if(crossLayer){
    const l=G.layers[1]
    for(const a of crossLayer.arcs){
      if(!a.active&&!a.tangent&&!crossLayer.pair.includes(a.id))continue
      const f=flags[a.id],curve=u=>project(arc(l,f,u))
      line(samples(48,curve),a.id===crossLayer.pair[0]?mint:a.id===crossLayer.pair[1]?blue:orange,2.4)
      if(a.active&&a.cuts.length===2)line(samples(24,t=>curve(a.cuts[0].u+t*(a.cuts[1].u-a.cuts[0].u))),pink,5)
      for(const c of a.cuts)dot(curve(c.u),4,a.tangent?orange:pink,ice)
    }
  }
  return hits
}
export function rhythm(canvas,F,S){
  const {w,h,line,label,dot}=pen(canvas),x=a=>12+(w-24)*a/360
  function height(a){
    const size=sizes(F.d,S.fit,S.s,a,S.share)
    return S.fit==='contact'?size.gain:1
  }
  const y=a=>h-19-(h-30)*(height(a)-1)/.155
  for(let i=0;i<=360;i+=30){
    line([[x(i),7],[x(i),h-16]],dim,1,.2,[2,4])
    if(i%60===0)label(i+'°',[x(i),h-6],dim,10)
  }
  line(samples(360,t=>[x(t*360),y(t*360)]),blue,1.6)
  const a=S.theta
  line([[x(a),3],[x(a),h-15]],mint,1.1)
  dot([x(a),y(a)],3.8,mint,'',6)
}
export function graph(canvas,test,selected){
  const {w,h,line,dot,label}=pen(canvas),r=.39*Math.min(w,h)
  // Three incident flags form one group per corner. Compare fixed labels.
  const place=(q,radius=r)=>{
    const a=rad*((q&7)*45+((q>>3)-1)*11-90)
    return [w/2+radius*Math.cos(a),h/2+radius*Math.sin(a)]
  }
  for(const [a,b] of triangles)line([place(a),place(b)],'#344d66',4)
  for(const [a,b] of links)line([place(a),place(b)],'#8caaba',1.3,.5)
  for(const {a,b,i,j,kept} of test.pairs){
    const focus=a===selected||b===selected
    line([place(i),place(j)],kept?mint:orange,focus?3.8:1.5,focus?1:.64,kept||focus?[]:[4,5])
  }
  for(const v of V)label('v'+v,place(8+v,r+33),dim,12)
  const active=[test.map[selected],test.map[flags[selected].rev]]
  for(const f of flags){
    const q=f.id,p=place(q),on=active.includes(q)
    dot(p,on?14:11,on?'#2a455e':'#0c1827',on?ice:channels[f.j],on?9:0)
    label(q,p,ice,12)
  }
}
export function lattice(canvas,words,S){
  const {w,h,line,dot,label,c}=pen(canvas),dx=Math.min(w*.45,h*.67),dy=h*.48
  const bw=Math.min(118,dx*.40),bh=Math.min(76,h*.16),pos=i=>[
    w/2+((i&1)-.5)*dx+(((i>>1)&1)-.5)*dx*.5,
    h/2-((i>>2)-.5)*dy-(((i>>1)&1)-.5)*dy*.55]
  const hits=[]
  for(const i of V)for(const j of I)if(!(i&(1<<j))){
    const a=pos(i),b=pos(i^(1<<j))
    const count=V.filter(v=>v&(1<<j)&&words[i]&(1<<(8*j+v))).length
    line([a,b],count?channels[j]:'#476179',count?3:1.5,.85,count?[]:[3,4])
    if(count)label(count,lerp(a,b,.5),ice,13)
  }
  for(const i of V){
    const [x,y]=pos(i),on=S.cell===i,sign=S.mask&(1<<i)?'−':'+'
    hits.push({x,y,id:i,bw,bh})
    c.beginPath();c.roundRect(x-bw/2,y-bh/2,bw,bh,7)
    c.fillStyle=on?'#1c354c':'#0b1725';c.fill()
    c.setLineDash([]);c.strokeStyle=on?mint:'#405d77';c.lineWidth=on?2:1;c.stroke()
    label('C'+i+' '+sign+(S.normal?'':' · '+S.diags[i]),[x,y-bh*.28],ice,bw<80?9:12)
    for(const j of I)for(const v of V){
      const set=words[i]&(1<<(8*j+v)),p=[x+(v-3.5)*bw/10,y+(j-.3)*bh*.18]
      dot(p,Math.min(bw*.035,bh*.055),set?channels[j]:'#2b4156','',set?5:0)
    }
  }
  return hits
}
