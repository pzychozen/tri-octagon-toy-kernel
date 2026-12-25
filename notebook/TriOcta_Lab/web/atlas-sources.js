export const esc=v=>String(v??'').replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
export const pin='83a7c0f5e21e1314a7fcf542dafebd2556433ff7'
export function reference(p,label,n){
  if(p.startsWith('Desktop/'))return '<span title="'+esc(p)+'">'+esc(label)+'</span>'
  const url='https://github.com/pzychozen/trioctagon-physics/blob/'+pin+'/'+p.split('/').map(encodeURIComponent).join('/')+(n?'#L'+n:'')
  return '<a target="_blank" rel="noopener noreferrer" href="'+url+'">'+esc(label)+' ↗</a>'
}
let cache,query='',type='All',area='',limit=20,records
const greek=Object.fromEntries(Array.from('αβγδεζηθικλμνξοπρστυφχψω').map((letter,i)=>
  [letter,'alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau upsilon phi chi psi omega'.split(' ')[i]]))
const norm=s=>String(s).toLowerCase().normalize('NFKD').replace(/[\u0300-\u036f]/g,'')
  .replaceAll('\\displaystyle','').replace(/[α-ω]/gu,x=>' '+(greek[x]||x)+' ')
function index(data){
  const rows=[],titles=new Map(data.papers.map(([id,title])=>[id,title]))
  function add(kind,title,detail,refs,extra=''){
    const paths=refs.map(([i])=>data.files[i][0])
    rows.push({kind,title,detail,refs,paths,extra,search:norm([title,detail,...paths,extra].join(' '))})
  }
  for(const [id,title,lane,edition,i,scope] of data.papers)add('Papers',id+' · '+title,edition+' · '+lane,[[i,0]],scope)
  for(const [id,p,statement,premises,refs,limits] of data.claims)add('Claims',id+' · '+(titles.get(p)||p),statement,refs,[...premises,...limits].join(' '))
  for(const [body,refs] of data.displays)add('Formulas',body,refs.length===1?'1 text occurrence':refs.length+' text occurrences',refs)
  for(const [i,n,kind,text,papers,id] of data.locations)add('Locators',text,kind.replaceAll('_',' ')+' · '+papers+' · '+id,[[i,n]])
  data.files.forEach(([p,title,matched],i)=>add('Files',p.split('/').at(-1),title||'',[[i,0]],matched?'Same bytes as accepted reference':''))
  return rows
}
export async function sources(el,tools,choose){
  el.textContent='Opening the local index…'
  try{
    cache??=await (await fetch('/atlas-data.json')).json()
    if(cache.pin!==pin)throw Error('Source snapshot mismatch')
    records??=index(cache)
  }catch(e){el.textContent='Index unavailable. '+e.message;return}
  if(!el.isConnected)return
  const options=(labels,value)=>labels.map(x=>'<option '+(x===value?'selected':'')+'>'+esc(x)+'</option>').join('')
  el.innerHTML='<div class="ma-searchbar"><input id="maQ" type="search" aria-label="Search sources" placeholder="Search by paper, formula, result or path" value="'+esc(query)+'"><select id="maType" aria-label="Record type">'+options(['All','Papers','Claims','Formulas','Locators','Files'],type)+'</select><select id="maArea" aria-label="Collection"><option value="">All collections</option>'+options(Object.keys(cache.summary.roots),area)+'</select></div>'+
    '<div id="maCount" aria-live="polite"></div><p class="ma-info">'+cache.papers.length+' catalog entries · '+cache.claims.length+' claims with verified source links · '+cache.displays.length.toLocaleString('en-US')+' distinct display texts · '+cache.locations.length.toLocaleString('en-US')+' locators · '+cache.files.length.toLocaleString('en-US')+' files. Formula matches use whitespace and label normalization. Similar notation can describe different models. ZIP members are indexed separately in the research folder.</p><div id="maHits"></div><button id="maMore">Show more</button>'
  const get=s=>el.querySelector(s)
  const draw=()=>{
    const terms=norm(query).trim().split(/\s+/).filter(Boolean)
    const matches=records.filter(r=>(type==='All'||r.kind===type)&&(!area||r.paths.some(p=>p.startsWith(area+'/')))&&terms.every(t=>r.search.includes(t)))
    get('#maCount').textContent=matches.length.toLocaleString('en-US')+' matches · '+pin.slice(0,8)+' · links open the pinned GitHub source'
    get('#maHits').innerHTML=matches.slice(0,limit).map(r=>{
      const refs=r.refs.filter(([i])=>!area||cache.files[i][0].startsWith(area+'/')).map(([i,n])=>{
        const p=cache.files[i][0]
        return reference(p,p+(n?' · L'+n:''),n)
      })
      const buttons=tools.filter(a=>a.sources.some(s=>r.paths.includes(s.path))).map(a=>'<button data-experiment="'+a.id+'">'+esc(a.title)+' →</button>').join('')
      return '<article class="panel"><h3>'+r.kind+'</h3><strong class="'+(r.kind==='Formulas'?'ma-tex':'')+'">'+esc(r.title)+'</strong><p>'+esc(r.detail)+'</p>'+(r.extra?'<p class="ma-info">'+esc(r.extra)+'</p>':'')+
        '<div class="ma-ref">'+refs[0]+(refs.length>1?'<details><summary>'+ (refs.length-1)+' other locations</summary>'+refs.slice(1).join('<br>')+'</details>':'')+'</div>'+buttons+'</article>'
    }).join('')||'<p>No matches. Try fewer terms or choose All collections.</p>'
    get('#maMore').hidden=limit>=matches.length
  }
  get('#maQ').oninput=e=>{query=e.target.value;limit=20;draw()}
  get('#maType').onchange=e=>{type=e.target.value;limit=20;draw()}
  get('#maArea').onchange=e=>{area=e.target.value;limit=20;draw()}
  get('#maMore').onclick=()=>{limit+=40;draw()}
  get('#maHits').onclick=e=>{if(e.target.dataset.experiment)choose(e.target.dataset.experiment)}
  draw()
}
