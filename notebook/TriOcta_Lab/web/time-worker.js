import {cell,node} from './time-math.js'
self.onmessage=({data:{p,g}})=>{
  const cells=[]
  let best=0
  for(let i=0;i<g.rows;i++){
    for(let j=0;j<g.cols;j++){
      const item=cell({...p,...node(g,i,j)})
      cells.push(item)
      if(item.gain>cells[best].gain)best=cells.length-1
    }
    if(i%Math.ceil(g.rows/80)===0)self.postMessage({done:i+1})
  }
  self.postMessage({cells,best})
}
