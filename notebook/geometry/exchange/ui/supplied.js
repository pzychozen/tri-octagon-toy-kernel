for(let i=0;i<3;i++)for(let j=0;j<2;j++){
 document.querySelectorAll('#orbit button')[i].click();press(j?'seg':'stg');
 const n=[[10,4],[6,0],[10,4]][i][j],m=i===1?(j?0:3):1;
 assert(+txt('cnt')===n && +txt('rc')===m,'counts');
 assert(txt('state')===(m?'Swap':'Return'),'outcome');
 press('from');width();
 for(let k=0;k<n;k++){press('next');clean('plot');assert(Math.abs(Math.abs(parseFloat(txt('bearing')))%90-45)<.02,'diagonal');}
 for(let k=0;k<m;k++){press('perp');clean('plot');}
 press('to'); clean('plot');
}
note('All six supplied paths and 34 diagonals passed.');
