import {compute} from './portal-math.js'
self.onmessage=({data})=>{
  try{self.postMessage({result:compute(data)})}
  catch(e){self.postMessage({error:e.message})}
}
