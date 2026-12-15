// Select the nth path in the acyclic catalogue, then compute its least seed.
function assemble(id) {
 const serial=id, S='LLRLRRLLL';
 const ensure=b=>{if(!b)throw Error('Unexpected strip or seed')};
 ensure(Number.isInteger(id)&&id>=1&&id<=79546);
 let v=0,start=0,count=0,lines=[];
 while(v!==-1){
   const edge=graph[v].find(link=>{if(id<=link[3])return true;id-=link[3];return false});
   ensure(edge);
   const [next,d,row]=edge;
   lines.push(row.map(([x,h,g])=>[start+x,h,g]));
   start+=d;count+=row.length;v=next;
 }
 let x=0,y=0,h=lines[0][0][1],h0=h,turns='',pose=[];
 const indices=new Uint16Array(lines.length),rays=new Map();
 for(let t=0;t<count;t++){
    const k=x+y;
    const [a,d,g]=lines[k][indices[k]++];
    ensure(x===a&&h===d&&((g-h)&1));
    pose.push([x,y,h]);
    const r=(-x)&1,q=(-x-r)/2,m=k*2+r;
    if(!rays.has(m))rays.set(m,[]);
    rays.get(m).push({q,t});
    turns+=((g-h+4)%4===1?'R':'L');
    h=g;x+=direction[g][0];y+=direction[g][1];
 }
 ensure(x===-2&&y===2&&h===h0);
 const changes=new Int32Array(count);
 let cost=0;
 const required=(i,n)=>S.slice(0,n-i)!==S.slice(i,n);
 for(const list of rays.values()){
    list.sort((a,b)=>b.q-a.q||a.t-b.t);
    const n=list.length;
    ensure(list.map(e=>turns[e.t]).join('')===S.slice(0,n));
    for(let i=0;i<n;i++){
      const point=list[i], need=required(i,n);
      if(i>0&&need)cost+=list[i-1].q-point.q;
      changes[point.t]=Number(required(i+1,n))-Number(need);
    }
 }
 let best=cost,phase=0;
 for(let i=0;i<count;i++){
    if(cost<best){phase=i;best=cost}
    cost+=changes[i];
 }
 const [baseX,baseY,heading]=pose[phase];
 function orient(a,b){
   for(let d=0;d<heading;d++){const old=a;a=-b;b=old}
   return [a,b];
 }
 const seed=[];
 for(const [m,list]of rays){
    let prev;
    for(let i=0;i<list.length;i++){
      const q=list[i].q+Number(list[i].t<phase);
      if(i>0&&required(i,list.length)){
        for(let j=q;j<prev;j++){
          const siteX=-2*j-(m&1),siteY=(m>>1)-siteX;
          ensure(i>0&&i<7);
          seed.push([...orient(siteX-baseX,siteY-baseY),i]);
        }
      }
      prev=q;
    }
 }
 ensure(seed.length===best);
 return {id:serial,source:'Construction '+serial,k:9,cycle:turns.slice(phase)+turns.slice(0,phase),
         delta:orient(-2,2),seed,phase};
}

