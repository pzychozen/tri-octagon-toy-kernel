// Research 045. Pure functions on the user's explicit inputs. Lengths in panel widths.
import {mesh} from './atlas-mesh.js'
import {ratio,rad,frame,geometry,wires} from './cube-math.js'
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const range=(a,b,n=200)=>seq(n+1,i=>a+(b-a)*i/n)
const line=(name,x,y,style='line')=>({name,x,y,style})
const plot=(title,xLabel,yLabel,...series)=>({title,xLabel,yLabel,series})
const control=(key,label,min,max,step,value)=>({key,label,min,max,step,value})
const select=(key,label,options,value)=>({key,label,options,value})
const src=(path,label,locator)=>({path,label,locator})
const fixed=x=>Number(x.toPrecision(7)).toString()
const blend=(x,y,d)=>x.map((z,j)=>z*(1-d)+y[j]*d)
const loop=(indices)=>[...indices,indices[0]]
const s=Math.SQRT2-1,h=s/2,r=Math.sqrt(3)/6,a=(1-Math.SQRT2/2)/2
const fam='research/twisted_hex_crystal_registration_v0.1/family_analysis/'
const boundary='research/spherical_edge_extensions/accepted/boundary12/'
const bridge='research/phase_bridge_III/PHASE_BRIDGE_III_ACCEPTED_RESULTS.md'
const color=['#5be2cd','#ffb372','#90abff','#fc8fae','#c4acff']
const path3=(xyz,i=0,opacity=1,width=1.4,fill=0)=>({xyz,color:color[i],opacity,width,fill})
const dots3=(xyz,i=0,size=3)=>({xyz,color:color[i],size})
const host=mesh.panels.map(face=>path3(loop(face).map(i=>mesh.vertices[i]),2,.46,1,.045))
const folded=frame({vertices:mesh.vertices,faces:mesh.panels})
// Hold w fixed. Compare both crystal hands with the positive-turn cube
// in the same centered Paper C coordinates. Order lower apices by panel.
export function compareTips(u){
  const m=h*u,angle=Math.atan(m/r)/rad
  const {points}=geometry(folded,'contact',.84,angle,0).layers[0]
  const tips=[1,-1].flatMap(sign=>[2,0,1].map((k,i)=>{
    const phi=2*Math.PI*k/3-Math.PI/2,c=Math.cos(phi),d=Math.sin(phi)
    const xyz=[r*c+sign*m*d,r*d-sign*m*c,-.5],vertex=(sign===1?[2,4,1]:[6,5,3])[i],p=points[vertex]
    return {sign,panel:i,apex:k,vertex,xyz,xyGap:Math.hypot(p[0]-xyz[0],p[1]-xyz[1]),height:p[2]-xyz[2]}
  }))
  return {points,tips,angle}
}
const xtal={
  id:'crystal',title:'Twisted hex crystal',summary:'Follow a horizontal slice through the folded triangular band. Compare the changing footprint with the cube’s contact law at the same angle.',
  formula:'A(t) = I − (t/r)J  ·  δ = atan(t/r)  ·  |A(t)e| = sec δ  ·  r = √3/6',
  sources:[src(fam+'SIGNED_FAMILY_IDENTITIES.md','Signed vertices & slices','Footprint polar law and actual triangulated sections'),
    src(fam+'ZERO_STATE_ANALYSIS.md','Handedness at zero','Exact symmetry groups'),src(mesh.crystalSource,'Face inventory','F₊ and reflected F₋')],
  controls:[control('u','Edge offset  |t| / h',0,1,.0001,.8),select('hand','Face connectivity',{plus:'Positive · F₊',minus:'Mirror · F₋'},'plus'),
    control('level','Section depth λ',0,1,.005,.5),select('host','Show panels',{yes:'Folded host',no:'Crystal alone'},'yes'),
    select('reading','Section plot',{radius:'Radii vs depth',gap:'Squared gap vs twist',mirror:'Orbit vs scaffold',cube:'Cube · both hands'},'radius')],
  presets:[{name:'Zero twist',values:{u:0}},{name:'Cube turn',values:{u:1/(6*h),reading:'cube'}},{name:'Edge end',values:{u:1}},{name:'Mirror',values:{hand:'minus'}},{name:'Fixed gap',values:{reading:'gap'}},{name:'Equal radii',values:{u:1/(6*h),reading:'mirror'}}],
  compute({u,hand,level,host:show,reading}){
    const sign=hand==='plus'?1:-1,t=sign*u*h,q=t/r,angle=Math.atan(q)/rad
    const ring=(count,radius,z,offset)=>seq(count,i=>{
      const phi=2*Math.PI*i/count-Math.PI/2,x=Math.cos(phi),y=Math.sin(phi)
      return [radius*(x+offset*y),radius*(y-offset*x),z]
    })
    const T=ring(6,a,h,0),B=ring(6,a,-h,q),U=ring(3,r,.5,0),L=ring(3,r,-.5,q)
    const pts=[...T,...B,...U,...L],faces=mesh[hand]
    // F₋ reflects both lower-index offsets and the order around the band.
    const slice=l=>seq(6,j=>{
      const i=(6+sign*j)%6
      return [1,2].map(m=>blend(T[i],B[(i+m*sign+6)%6],l))
    }).flat()
    const cross=slice(level),xy=p=>Math.hypot(p[0],p[1])
    const angles=range(0,Math.atan(h/r)/rad),depth=range(0,1,100),sections=depth.map(slice)
    const gain=Math.hypot(1,q),gap=(xy(cross[0])**2-xy(cross[1])**2)/a**2
    const scaffold=T.map((p,i)=>blend(p,B[i],level))
    const mag=(x,j)=>Math.hypot(1-level+level*(Math.cos(j*Math.PI/3)+Math.tan(x*rad)*Math.sin(j*Math.PI/3)),level*(Math.sin(j*Math.PI/3)-Math.tan(x*rad)*Math.cos(j*Math.PI/3)))
    const overlay=reading==='cube'?compareTips(u):null
    const second=overlay?plot('Planar separation by cube corner','cube vertex','XY gap / w',
      ...[1,-1].map(s=>{
        const tips=overlay.tips.filter(p=>p.sign===s)
        return line(s===1?'F₊':'F₋',tips.map(p=>p.vertex),tips.map(p=>p.xyGap),'scatter')
      })):reading==='gap'?plot('Squared gap at this depth','|δ| · degrees','(S² − D²) / a²',
      line('Measured',angles,angles.map(x=>mag(x,1)**2-mag(x,2)**2)),line('2λ(1−λ)',angles,angles.map(()=>2*level*(1-level)),'dashed'),line('Slice',[Math.abs(angle)],[gap],'scatter')):
      reading==='mirror'?plot('Where S meets the scaffold radius','|δ| · degrees','(S² − ref²) / a²',
        line('Difference',angles,angles.map(x=>mag(x,1)**2-mag(x,0)**2)),line('Zero',[0,angles.at(-1)],[0,0],'dashed'),line('Cube turn',[30],[0],'scatter')):
      plot('Two section orbits','depth λ','radius / w',line('S',depth,sections.map(z=>xy(z[0]))),line('D',depth,sections.map(z=>xy(z[1]))),line('Scaffold',depth,depth.map(l=>a*Math.hypot(1,l*q)),'dashed'),line('Slice',[level,level],[xy(cross[0]),xy(cross[1])],'both'))
    if(overlay){second.xRange=[1,6];second.xTicks=['1','2','3','4','5','6'];second.yRange=[0,.33]}
    return {
      metrics:[['Signed twist δ',fixed(angle)+'°'],['Crystal scale',fixed(gain)],['Cube scale',fixed(ratio(angle))],overlay?['Max XY gap / w',Math.max(...overlay.tips.map(p=>p.xyGap)).toExponential(2)]:['Section radii',fixed(xy(cross[0]))+' / '+fixed(xy(cross[1]))]],
      plots:[plot('Footprint vs cube','|δ| · degrees','relative scale',line('Crystal',angles,angles.map(x=>1/Math.cos(x*rad))),line('Cube',angles,angles.map(ratio),'dashed'),line('Here',[Math.abs(angle)],[gain],'scatter')),
        second],
      notes:[...(overlay?['Choose Top. At 30° the two lower apex triplets coincide in projection with vertices 2, 4, 1 and 6, 5, 3. Reset view to see the height gaps. The cube rotates in the positive direction.']:[]),
        'A shared secant law holds through |δ| = 30°. The cube then switches its supporting corner. Matching the angles is a new comparison.',
        'The measured squared radius gap divided by a² is '+fixed(gap)+'. It equals 2λ(1−λ) at every twist. At 30° the S orbit and the equal-index scaffold have the same radii at every depth, with opposite angular offsets.',
        'At zero the two surfaces share vertices and retain opposite connectivity. The scaffold joins equal indices for comparison.',
        'The six host contacts permit this family. Neither a specific member nor a physical rotation rate follows from the contacts.'],
      scene:{caption:overlay?'Violet cube · lower tips of both hands · Top for XY':'Section in pink · fixed upper and moving lower contacts',radius:show==='yes'?.68:.6,
        paths:[...(show==='yes'?host:[]),...faces.map((f,j)=>path3(loop(f).map(i=>pts[i]),j<12?0:1,overlay?.28:.7,1.25,overlay?.02:.105)),path3(loop(cross),3,1,2.7,.16),
          ...(overlay?[...wires.map(edge=>path3(edge.map(i=>overlay.points[i]),4,.9,1.8)),...overlay.tips.map(t=>path3([t.xyz,overlay.points[t.vertex]],t.sign===1?0:1,.65,1.2))]:[])],
        dots:[dots3([...T,...B],0,2.5),dots3([...U,...L],1,4),dots3(cross,3,2.5),...(reading==='mirror'?[dots3(scaffold,2,3.5)]:[]),
          ...(overlay?[dots3(overlay.points,4,6),...overlay.tips.map(t=>dots3([t.xyz],t.sign===1?0:1,3.5))]:[])]},
      geometry:{t,angle,level,pts,faces,cross,scaffold,gap,overlay,sourceSHA256:mesh.crystalHash}
    }
  }
}

const turn=2*Math.PI
function bessel0(x){
  let v=1,z=1
  for(let j=1;j<=35;j++){z*=-x*x/(4*j*j);v+=z}
  return v
}
// Integrate over angle. Include every interior extremum of the primitive.
// 1/3 Simpson quadrature in each small interval, with explicit return at 2π.
export function h1({rho,phase,E,A,nu,k},n=512){
  const start=phase*rad,rate=x=>nu*Math.sin(E+A*Math.sin(x))
  const M=turn*nu*Math.sin(E)*bessel0(A)
  const val=y=>y+k*(y+Math.expm1(-y))
  const f0=val(-Math.log1p(-rho))
  const inverse=z=>{
    if(z<=0)return 0
    let lo=0,hi=z/Math.min(1,1+k)
    for(let i=0;i<58;i++){const y=(lo+hi)/2;if(val(y)<z)lo=y;else hi=y}
    return -Math.expm1(-(lo+hi)/2)
  }
  const nodes=range(start,start+turn,n)
  if(A>0)for(let j=Math.ceil((E-A)/Math.PI);j<=Math.floor((E+A)/Math.PI);j++){
    const a=Math.asin(Math.min(1,Math.max(-1,(j*Math.PI-E)/A)))
    for(const b of [a,Math.PI-a]){
      const x=b+Math.ceil((start-b)/turn)*turn
      if(x>start&&x<start+turn)nodes.push(x)
    }
  }
  nodes.sort((a,b)=>a-b)
  const cumulative=[0]
  for(let i=1;i<nodes.length;i++){
    const a=nodes[i-1],b=nodes[i]
    cumulative.push(cumulative.at(-1)+(b-a)/6*(rate(a)+4*rate((a+b)/2)+rate(b)))
  }
  const low=f0+Math.min(...cumulative)
  const fate=low<=0?'Lower exit · turn 1':M<0?'Later lower exit':M===0?'Closed orbit':'Approaches 1'
  const x=[],rhoPath=[],path=[],pred=[],sections=[]
  let exit=null
  for(let j=0;j<4&&!exit;j++){
    sections.push([j,inverse(f0+j*M)])
    for(let i=0;i<nodes.length;i++){
      if(i===0&&j)continue
      const t=j+(nodes[i]-start)/turn,z=f0+j*M+cumulative[i]
      if(z<=0){
        const u=x.at(-1)+(t-x.at(-1))*path.at(-1)/(path.at(-1)-z)
        x.push(u);path.push(0);rhoPath.push(0);exit=u;break
      }
      x.push(t);path.push(z);rhoPath.push(inverse(z))
    }
    if(!exit&&j===3)sections.push([4,inverse(f0+4*M)])
  }
  for(const t of x)pred.push(f0+M*t)
  return {x,rhoPath,path,pred,f0,low,M,sections,fate,exit,error:Math.abs(M-cumulative.at(-1))}
}
const returns={
  id:'clock-return',title:'Clock return map',summary:'Follow a continuously advancing phase through four turns. Vary the warp to test whether the first turn is even possible before using the mean drift.',
  formula:'S = sin(E₀ + A sin φ)  ·  v = 1 + κρ  ·  F = −(1 + κ) log(1 − ρ) − κρ  ·  ΔF = 2πν sin(E₀) J₀(A)',
  sources:[src(bridge,'Phase Bridge III','§2 · positive clock, full-turn survival and drift')],
  controls:[control('rho','Initial ρ',.001,.95,.001,.35),control('phase','Initial phase °',0,360,1,180),
    control('E','Bias E₀',-1,1,.01,.2),control('A','Drive A',0,5,.01,1.4),control('nu','Strength ν',0,.4,.001,.2),control('k','Warp κ',-.9,8,.1,1)],
  presets:[{name:'Zero drift',values:{E:0,rho:.6}},{name:'Early exit',values:{rho:.21,k:0}},{name:'Rescue',values:{rho:.21,k:8}},{name:'Late exit',values:{rho:.55,E:-.2}}],
  compute(p){
    const r=h1(p),near=Math.abs(r.low)<1e-9||(r.M!==0&&Math.abs(r.M)<1e-10)
    return {
      metrics:[['Turn drift m',fixed(r.M)],['First-turn minimum F',fixed(r.low)],['Mean check |error|',r.error.toExponential(1)],['Strip prediction',near?'Near boundary':r.fate]],
      plots:[plot('The advancing strip','phase turns','ρ',line('Trajectory',r.x,r.rhoPath),line('Returns',r.sections.map(v=>v[0]),r.sections.map(v=>v[1]),'scatter')),
        plot('Integral coordinate','phase turns','F',line('F along path',r.x,r.path),line('Secular trend',r.x,r.pred,'dashed'),line('Exit boundary',[0,r.x.at(-1)],[0,0],'dashed'))],
      notes:['This continuous comparison uses a chosen positive linear clock. The discrete recursive time experiment has its own update law.',
        'Compare Early exit and Rescue. The same mean drift can give different first-turn outcomes. The minimum uses the full forcing primitive even if the physical trace stops early.',
        'Simpson quadrature includes stationary phases. The mean check uses the Bessel series. A zero marks contact with the open strip boundary. No continuation is imposed.'],
      check:{exitTurns:r.exit,F0:r.f0,m:r.M,minimumF:r.low,meanError:r.error}
    }
  }
}

export function splaySpectrum({g,K,k,alpha}){
  // ε = 1, k constrained above 3g.
  const r2=k-3*g,a=-2*r2+1.5*g,d=1.5*g-9*K,tau=a+d,D=a*d-2.25*g*g
  const threshold=tau<0&&D>0?Math.abs(tau)*Math.sqrt(D)/(1.5*g*r2):null
  const at=b=>{
    const x=tau*tau-4*D,y=6*g*r2*b,mag=Math.hypot(x,y)
    const u=Math.sqrt((mag+x)/2),v=u?Math.abs(y)/(2*u):Math.sqrt((mag-x)/2)
    return [(tau+u)/2,v/2,(tau-u)/2]
  }
  return {r2,a,d,tau,D,threshold,critical:threshold===null?null:Math.sqrt(D),at,current:at(alpha)}
}
const threshold={
  id:'splay',title:'Local clock stability',summary:'Perturb the three phases spaced 120° apart. Test the exact linear crossing criterion for identical channels with an action-dependent clock and ε = 1.',
  formula:'r² = k − 3g  ·  ω′(I) = α  ·  (λ² − τλ + D)² + (3g r²α / 2)² = 0',
  sources:[src(bridge,'Phase Bridge III','§§4–5 · transverse spectrum and nonlinear limits'),src('research/phase_bridge_II/PHASE_BRIDGE_II_CODEX_REVIEW.md','Phase Bridge II','§3 · continuous parent and splitting')],
  controls:[control('g','Graph coupling g',.2,1,.01,1),control('K','Third harmonic K',0,1.5,.01,1),control('k','Common k',3.1,8,.1,6),control('alpha','Clock slope α',-40,40,.01,15)],
  presets:[{name:'Below',values:{alpha:14.9}},{name:'Above',values:{alpha:15.05}},{name:'Reversed',values:{alpha:-15.05}},{name:'No stable start',values:{K:0}}],
  compute(p){
    const {r2,tau,D,threshold:t,critical,at,current}=splaySpectrum(p)
    const x=range(0,Math.max(25,Math.abs(p.alpha)*1.1,(t??0)*1.2)),spec=x.map(at)
    return {
      metrics:[['Critical |α|',t===null?'Outside criterion':fixed(t)],['Crossing |ω|',critical===null?'—':fixed(critical)],['Leading Re λ',fixed(current[0])],['Radial λ',fixed(-2*r2)]],
      plots:[plot('Transverse growth','|α|','Re λ',line('Leading pair',x,spec.map(z=>z[0])),line('Neutral',[0,x.at(-1)],[0,0],'dashed'),line('Here',[Math.abs(p.alpha)],[current[0]],'scatter')),
        plot('Complex root paths','Re λ','Im λ',...[-1,1].flatMap(s=>[0,2].map(j=>line((j?'Fast':'Slow')+(s>0?' +':' −'),spec.map(z=>z[j]),spec.map(z=>s*z[1])))),line('Here',[current[0],current[0]],[current[1],-current[1]],'scatter'))],
      notes:['τ = '+fixed(tau)+' and D = '+fixed(D)+'. The threshold requires τ < 0 and D > 0. The neutral common phase has been removed.',
        'For g = K = 1 and k = 6 the threshold is 4√14. Reversing the slope exchanges the conjugate roots.',
        'This is a linear stability test of a specified continuous field. The nonlinear transition and the discrete map require separate tests.'],
      spectrum:{r2,tau,D,threshold:t,critical,current}
    }
  }
}

const names={original:'Original',A:'A · first meeting',B:'B · last meeting',R_equals_w:'R = w',t_equals_w:'t = w',assigned_R10:'R = 10w',assigned_RT:'R = πeφ w',manual:'Free extension'}
export function branchSet(state,ell,width){
  if(!(width>0&&Number.isFinite(width)&&ell>=0&&Number.isFinite(ell))||!Object.hasOwn(names,state))throw Error('Select a valid preset, nonnegative extension and positive width.')
  const t=state==='manual'?h+ell:state==='original'?h:mesh.fixed[state].t_over_w
  const event=mesh.events[state]||null
  const branches=mesh.edges.flatMap(edge=>[-1,1].map((sign,j)=>{
    const label=edge.id+(j?'+':'-'),direction=edge.unit_direction.map(x=>sign*x)
    const point=edge.midpoint.map((m,k)=>m+t*direction[k])
    return {label,edge:edge.id,sign,endpoint:edge.vertices[j],direction,point,scaled:point.map(x=>x*width),dot:event?.dots[label]??null}
  }))
  return {t,R:Math.hypot(t,1/Math.sqrt(3)),C:2*t,ell:t-h,branches,event}
}
const spheres={
  id:'edge-rays',title:'Spherical edge meetings',summary:'Extend 21 supporting lines through the same sphere. Follow all 42 oriented endpoints and inspect two distinct meanings of a length equal to one panel width.',
  formula:'qₑ± = mₑ ± t uₑ  ·  R² = w²/3 + t²  ·  C = 2t  ·  ℓ = t − (√2 − 1)w/2',
  sources:[src(boundary+'BOUNDARY12_REPORT.md','Boundary 12','§§1–4 · lengths, split graph, hull'),src(mesh.boundarySource,'Branch and facet records','Paper C coordinates and exact incidence groups')],
  controls:[select('state','Radius selection',names,'A'),control('ell','Free extension ℓ / w',0,2,.0001,.5),control('width','Width w',.1,5,.05,1),
    select('layer','At exact meetings',{graph:'Split graph',hull:'Graph + convex hull',rays:'Endpoints only'},'graph'),
    select('focus','Highlight a line',Object.fromEntries([['all','All 21'],...mesh.edges.map(e=>[e.id,e.id+' · '+e.vertices.join(' → ')])]),'all')],
  presets:['original','A','B','manual'].map((state,i)=>({name:['Original','First · A','Last · B','Free'][i],values:{state}})),
  compute({state,ell,width,layer,focus}){
    const b=branchSet(state,ell,width),g=b.event
    const graph=g&&layer!=='rays',hull=g&&layer==='hull'
    const x=range(0,Math.max(1.2,b.ell*1.04))
    const picked=b.branches.filter(l=>l.edge===focus)
    const radii=x.map(e=>Math.hypot(h+e,1/Math.sqrt(3)))
    const dotLabels=new Set(b.branches.map(p=>p.dot))
    const points=b.branches.map(p=>p.point)
    const paths=[...host]
    if(hull) for(const f of g.faces)paths.push(path3(loop(f).map(i=>g.corners[i]),4,.7,1,.1))
    if(graph) for(const edge of g.edges)paths.push(path3(edge.map(i=>g.nodes[i]),0,.86))
    else for(let i=0;i<42;i+=2)paths.push(path3(points.slice(i,i+2),0,.7))
    if(picked.length)paths.push(path3(picked.map(p=>p.point),3,1,3.5))
    return {
      metrics:[['Sphere R / w',fixed(b.R)],['Chord C / w',fixed(b.C)],['Extension ℓ / w',fixed(b.ell)],['Certified dots',g?dotLabels.size+' of 42':'Unmerged · 42']],
      plots:[plot('Lengths along a line','extension ℓ / w','length / w',line('Chord',x,x.map(v=>s+2*v)),line('Radius',x,radii),line('Here',[b.ell,b.ell],[b.C,b.R],'scatter')),
        {...plot('Split graph vs convex hull','event','count',...['Graph V','Graph E','Hull E','Hull F'].map((name,i)=>line(name,[0,1,2],['original','A','B'].map(k=>{const a=mesh.events[k];return [a.nodes.length,a.edges.length,a.hullEdges,a.faces.length][i]}),'both'))),xTicks:['Start','A','B']}],
      notes:[g?'Graph V / E / cycle rank = '+[g.nodes.length,g.edges.length,g.edges.length-g.nodes.length+1].join(' / ')+'. Convex hull V / E / F = '+[g.corners.length,g.hullEdges,g.faces.length].join(' / ')+'.':'This comparison has 42 labelled markers. Only the three event presets certify coincidences and enable graph and hull layers.',
        'First meeting A has C = w. Last meeting B has ℓ = w on each end. Free extension never infers an event from a rounded coordinate.',
        'Width scales all lengths together. At this width C = '+fixed(b.C*width)+' and ℓ = '+fixed(b.ell*width)+'. No physical boundary is imposed.'],
      scene:{caption:names[state]+' · '+(picked.length?focus+' in pink':'42 branches')+(hull?' · hull in violet':''),radius:b.R*1.05,sphere:b.R,paths,dots:[
        ...(graph?[dots3(g.nodes,2,2.4)]:[]),dots3(points,1,3.2),dots3(picked.map(p=>p.point),3,5)]},
      geometry:{...b,width,state,sourceSHA256:mesh.boundaryHash}
    }
  }
}
const dual=z=>[1,2,0].map((i,k)=>z[i][0]*z[(k+2)%3][1]-z[i][1]*z[(k+2)%3][0])
const transform=(z,op)=>{
  const index=['vertical','swap'].includes(op)?[2,1,0]:[0,1,2]
  return index.map(i=>{
    const [x,y]=z[i]
    return [op==='vertical'?-x:x,op==='horizontal'?-y:y]
  })
}
const faceView={
  id:'face-transport',title:'Face transport',summary:'Attach one complex vector to each folded panel. Compare reflecting the shell with simply exchanging two channel labels.',
  formula:'vᵢ = Re Ωᵢ tᵢ + Im Ωᵢ e_z   ·   Aᵢⱼ = Im(conj Ωᵢ Ωⱼ)   ·   Z = (Aᴮᶜ, Aᶜᴬ, Aᴬᴮ)',
  sources:[src('research/folded_face_state/FOLDED_FACE_STATE_ATTACHMENT_v0.1.md','Folded-face attachment','Groups I–III · frames, transport and signed areas'),
    src('research/top_to_recursive_bridge/UNRESOLVED_INTERFACE_ASSUMPTIONS.md','Geometry to state','Adoption and unresolved interfaces')],
  controls:[select('op','Operation',{vertical:'Vertical mirror · A ↔ C',swap:'Only swap A and C',horizontal:'Horizontal mirror',none:'Identity'},'vertical'),
    control('phi','Common bearing °',-180,180,1,15),control('b','B relative to A °',-180,180,1,96),control('c','C relative to A °',-180,180,1,-42),
    control('size','C amplitude',0,1.4,.01,.8),select('target','Transport to',{A:'Panel A',B:'Panel B',C:'Panel C'},'A')],
  presets:[{name:'Spatial mirror',values:{}},{name:'Label swap',values:{op:'swap'}},{name:'Aligned',values:{b:0,c:0}},{name:'120°',values:{b:120,c:-120,size:1}}],
  compute({op,phi,b,c,size,target}){
    const phases=[0,b,c],amplitude=[1,1,size],k='ABC'.indexOf(target)
    const sample=p=>phases.map((v,i)=>[Math.cos((v+p)*rad)*amplitude[i],Math.sin((v+p)*rad)*amplitude[i]])
    const z=sample(phi),w=transform(z,op),base=dual(z),out=dual(w)
    const frames=folded.panels.map(({n:[x,y]})=>({center:[r*x,r*y,0],t:[-y,x,0]}))
    const decode=([x,y],j)=>[frames[j].t[0]*x,frames[j].t[1]*x,y]
    const arrows=w.map((p,i)=>decode(p,i)),transport=w.map(p=>decode(p,k))
    const tip=(v,i)=>v.map((x,j)=>frames[i].center[j]+.255*x)
    const tips=arrows.map(tip),joined=transport.map(p=>tip(p,k))
    const theta=range(-180,180,120),labels=['BC','CA','AB']
    const plotted=theta.map(p=>transform(sample(p),op))
    const cross=transport.map((v,i)=>{
      const u=transport[(i+1)%3],n=folded.panels[k].n
      return n[0]*(v[1]*u[2]-v[2]*u[1])+n[1]*(v[2]*u[0]-v[0]*u[2])
    })
    const error=Math.max(...[1,2,0].map((j,i)=>Math.abs(out[i]-cross[j])))
    return {
      metrics:[...labels.map((name,i)=>['Area '+name,fixed(out[i])]),['3D area error',error.toExponential(1)]],
      plots:[{...plot('Signed areas by pair','channel pair','area',line('Original',[0,1,2],base,'scatter'),line('Transformed',[0,1,2],out,'scatter')),xTicks:labels},
        plot('Common rotation','bearing °','component',line('Re A',theta,plotted.map(p=>p[0][0])),line('Im A',theta,plotted.map(p=>p[0][1])),line('Area AB',theta,plotted.map(p=>dual(p)[2]),'dashed'),line('Here',[phi],[out[2]],'scatter'))],
      notes:['The vertical mirror swaps A and C and changes the sign of the real coordinate. Its spatial sign cancels the permutation sign in Z. A label swap alone reverses Z after the same permutation.',
        'The three transported vectors use the same two quadratures on panel '+target+'. Their oriented cross products reproduce all three signed areas. A common rotation changes the vectors while preserving every area.',
        'This is a choice of tangent coordinates. The panel centres anchor the drawing and the arrow length is a display scale. No physical position law follows.'],
      scene:{caption:'A teal · B orange · C blue · copies meet on panel '+target,radius:.66,
        paths:[...host,...tips.map((p,i)=>path3([frames[i].center,p],i,1,3)),...joined.map((p,i)=>path3([frames[k].center,p],i,.86,2)),path3(loop(joined),4,.6,1,.1)],
        dots:[dots3(frames.map(f=>f.center),4,4),...tips.map((p,i)=>dots3([p,joined[i]],i,4))]},
      vectors:{z,w,base,out,arrows,transport,error}
    }
  }
}
export const instruments=[xtal,spheres,returns,threshold,faceView]
