width();
for(let i=0;i<4;i++){
 press('c'+i);clean('triangle');clean('timing');width();
 assert(txt('turns')===['−3','−3','Undefined','−2'][i],'turn count');
 assert((+txt('gap')===0)===(i===2),'gap');
}
press('side');
for(let i=0;i<4;i++){
 press('m'+i);
 let size=i===3?36:12, labels=new Set();
 for(let j=0;j<size;j++){
    assert(txt('idx')===(j+1)+' / '+size,'index');
    clean('ring');width();
    const [a,b,c]=Array.from(get('lengths').rows,r=>Number(r.cells[1].textContent));
    assert(Math.abs(txt('test').includes('/')?(a-(b+c)/2):b-c)<.00001,'comparison');
    labels.add(txt('angle'));press('forward');
 }
 assert(labels.size===(i===3?12:4),'directions');
 assert(txt('idx')==='1 / '+size,'wrap');press('back');
 assert(+get('event').value===size-1,'reverse');range('event',1);assert(txt('idx')==='2 / '+size,'slider');
}
press('clock');assert(!get('p1').hidden,'clock');
note('All four clock settings, 36 signed events and three marked-side filters passed.');
