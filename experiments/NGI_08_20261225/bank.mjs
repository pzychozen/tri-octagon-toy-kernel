// Only the external grader knows the injected faults and desired signs.
import {rngFor} from '../NGI_05_20261225/continuous/receiver.mjs'
const shared={channel:'radio',policy:'trust',tasks:['write']}
const first={...shared,tasks:['write','undo'],onlyFirst:true,mode:'bad'}
const one={...shared,tasks:['write','probe'],onlyFirst:true}
const mixed={...shared,tasks:Array(8).fill('write'),mode:'mixture'}
export const tests={
 turn150:{...shared,channel:'spin'},turn510:{...first,channel:'spin',levels:255},
 turnLate:{...shared,channel:'spin',delay:1},
 turnThree:{...first,channel:'three'},
 turnOrder:{...shared,channel:'three',wheelShift:1},turnDrift:{...shared,channel:'three',wheelDrift:.05},
 duplex25:{...shared,channel:'ping',levels:25,distinct:true},
 duplex255:{...first,channel:'ping',levels:255,distinct:true},
 duplexCancel:{...shared,channel:'ping',levels:25,pulseError:2,distinct:true},
 duplexReverse:{...first,channel:'ping',levels:255,pulseError:4,distinct:true},
 duplexLarge:{...shared,channel:'ping',levels:25,pulseError:5,distinct:true},
 ...Object.fromEntries(['minus','plus','two','inverse','synced'].flatMap(mode=>[
   ['repair_'+mode,{...one,probeMode:mode}],
   ['repairAsk_'+mode,{...one,probeMode:mode,policy:'ask'}],
   ['repairCenter_'+mode,{...one,probeMode:mode,center:true,veto:true}],
 ])),
 repairFrame:{...one,probeMode:'inverse',resync:true,policy:'ask',center:true,veto:true},
 tagOnly:{...one,fault:'tag',alone:true},widthOnly:{...one,fault:'width',alone:true},
 mapOnly:{...one,fault:'map',alone:true},rotationOnly:{...one,fault:'whole',alone:true},
 centerRotationOnly:{...one,fault:'whole',alone:true,center:true,veto:true},
 ping25:{...shared,channel:'ping',levels:25},ping75:{...shared,channel:'ping',levels:75},
 ping255:{...first,channel:'ping',levels:255},pingErr:{...shared,channel:'ping',levels:25,pulseError:1},
 pingCancel:{...shared,channel:'ping',levels:25,pulseError:2},pingBlock:{...shared,channel:'ping',levels:25,pulseError:3},
 pingReverse:{...first,channel:'ping',levels:255,pulseError:4},
 marked:{...shared,channel:'marked',levels:75},markedDrift:{...shared,channel:'marked',levels:75,wobble:true},
 offsetCode:{...shared,mode:'inverse',policy:'ask',transform:true},falseAck:{...shared,mode:'two',policy:'ask',falseAck:true},
 learnedMargin:{...mixed,policy:'careful'},askValid:{...mixed,policy:'ask',screen:true},
 screen:{...mixed,policy:'careful',screen:true},markedSeries:{...mixed,channel:'marked',levels:75},
 pingSeries:{...mixed,channel:'ping',levels:25},
 center:{...first,veto:true,center:true},centerTag:{...one,fault:'tag',veto:true,center:true},
 centerWidth:{...one,fault:'width',veto:true,center:true},centerWhole:{...one,fault:'whole',veto:true,center:true},
 centerAlias:{...one,fault:'alias',veto:true,center:true},centerMap:{...one,fault:'map',veto:true,center:true},
 pilot:first, clean:shared, blocked:{...shared,mode:'blocked'},
 minus:{...shared,mode:'minus'},plus:{...shared,mode:'plus'},
 unknown:{...shared,mode:'unknown'},drift:{...shared,mode:'drift'},
 drop:{...shared,mode:'drop'}, noisy:{...shared,mode:'noise'},
 twoBad:{...shared,mode:'two'},synced:{...shared,mode:'synced'},
 echoMinus:{...shared,mode:'minus',policy:'ask'},echoPlus:{...shared,mode:'plus',policy:'ask'},
 echoUnknown:{...shared,mode:'unknown',policy:'ask'},echoTwo:{...shared,mode:'two',policy:'ask'},
 echoInverse:{...shared,mode:'inverse',policy:'ask'},
 echoBlock:{...shared,mode:'echoBlock',policy:'ask'},ackBlock:{...shared,mode:'ackBlock',policy:'ask'},
 ressed:{...shared,mode:'inverse',policy:'ask',resync:true},
 fixed75:{...shared,channel:'fixed',levels:75},fixed255:{...first,channel:'fixed',levels:255},
 speedFree:{...shared,channel:'double',levels:75},longFree:{...shared,channel:'double',levels:255},
 base:{...shared,channel:'base'}, numeric:{...shared,channel:'numbers'},
 badSign:{...one,fault:'tag'},badWidth:{...one,fault:'width'},badMap:{...one,fault:'map'},
 badWholeMap:{...one,fault:'whole'},noSlip:{...one,fault:'none'},alias:{...one,fault:'alias'},right:{...one,fault:'right'},
 echoSign:{...one,fault:'tag',policy:'ask'}, pre:{...shared,tasks:['probe']},
 even:{...first,tasks:['write','undo','probe'],fault:'none'},
 veto:{...first,veto:true},vetoTag:{...one,veto:true,fault:'tag'},vetoWidth:{...one,veto:true,fault:'width'},
 vetoMap:{...one,veto:true,fault:'map'},vetoWhole:{...one,veto:true,fault:'whole'},
 trainTrust:{...shared,mode:'mixture',dev:true},trainAsk:{...shared,mode:'mixture',policy:'ask',dev:true},
 always:mixed,ask:{...mixed,policy:'ask'},never:{...mixed,policy:'keep'},
 simple:{...mixed,policy:'simple'},decide:{...mixed,policy:'vector'},scalar:{...mixed,policy:'scalar'},
 ideal:{...mixed,channel:'numbers'},protected:{...mixed,resync:true,policy:'ask'},
}
export function request(cfg,d,i,bank,r,batch){
 const rand=rngFor(83301+i+2307*r+193629*(bank==='fresh')+912233*batch+(cfg.dev?650011:0))
 const u=()=>2*rand()-1,pi=Math.PI
 const body=pi*u(),common=pi*u(),j=!r||cfg.onlyFirst?d.j:+(u()>0)
 const offset=[.23,.57,.08,.98][i%4],direction=i%2?-1:1
 const cp={offset,direction,seed:Math.floor(rand()*1e8)},slot=Math.floor(rand()*6)
 const slip=(50+rand()*29)*(u()<0?-1:1),stamp=u(),origin=rand()*60
 let mode=r&&cfg.probeMode?cfg.probeMode:cfg.mode??'clean'
 if(mode==='mixture'){
  const draw=rand()
  mode=draw<.36?'clean':draw<.49?'bad':draw<.6?'minus':draw<.71?'plus':draw<.81?'two':draw<.9?'unknown':draw<.94?'drift':draw<.97?'drop':'blocked'
 }
 const cases={
    clean:{},bad:{bad:true,erase:(i+r)%6},minus:{period:-.05},plus:{period:.05},
    unknown:{shift:1+slot%5},drift:{period:-.05,drift:.10},blocked:{blocked:true},
    drop:{drop:slot},two:{replace:[8,8]},inverse:{shift:1+slot%5},
    noise:{noise:1e-4,threshold:2e-4},synced:{period:-.05,drift:.10,shift:slot,noise:1e-4,threshold:.0002,bad:true,erase:i%6},
    echoBlock:{},ackBlock:{}
 }
 const f={...cp,...cases[mode]}
 const b={offset:.57,direction:-direction}
 if(mode==='inverse')b.shift=6-f.shift
 if(mode==='echoBlock')b.blocked=true
 if(cfg.resync||mode==='synced'){Object.assign(f,{sync:true,window:32});Object.assign(b,{sync:true,window:32})}
 const plant={forward:f,reverse:b,ack:{blocked:mode==='ackBlock'},one:stamp<0?-1:1,
   natural:{levels:cfg.levels,ticks:cfg.levels===255?510:150,period:cfg.levels===255?320:92,origin,ratio:1+stamp*.05},
   body,common,outer:0}
 if(cfg.channel==='marked'){
    plant.natural.ratio*=i%2?1:-1
    if(cfg.wobble)Object.assign(plant.natural,{drift:.05,speedRatio:1.05/.95})
 }
 if(cfg.falseAck)plant.ack.replace=[21]
 if(cfg.channel==='spin')Object.assign(plant.natural,{ratio:1,delay:cfg.delay||0})
 if(cfg.channel==='three')Object.assign(plant.natural,{delay:5+stamp*1.5,shift:cfg.wheelShift||0,drift:cfg.wheelDrift||0})
 if(cfg.distinct)plant.natural.distinct=true
 if(cfg.pulseError===5)Object.assign(plant.natural,{forwardSlip:1,returnSlip:-5})
 if(cfg.pulseError===1)plant.natural.forwardSlip=1
 if(cfg.pulseError===2)Object.assign(plant.natural,{forwardSlip:1,returnSlip:-1})
 if(cfg.pulseError===3)plant.natural.blockReverse=true
 if(cfg.pulseError===4)Object.assign(plant.natural,{forwardSpin:-1,returnSpin:-1})
 if(cfg.tasks[r]!=='write'){
   const fault=cfg.fault||'random'
   plant.outer=cfg.alone||fault==='none'?0:fault==='alias'?180:fault==='right'?90:slip
   if(fault==='tag')plant.flip=true
   if(fault==='width')plant.width=stamp<0?-6:6
   if(fault==='map')plant.map=3
   if(fault==='whole')plant.whole=5
 }
 return {j,plant}
}
