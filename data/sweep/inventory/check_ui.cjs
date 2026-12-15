// Node.js with no dependencies. Verify every interactive path ID.
const fs=require('node:fs'), vm=require('node:vm'),zlib=require('node:zlib');
const out=process.argv[2];
const script=fs.readFileSync(out+'/explorer.html','utf8').split('<script>')[1].split('let path=[]')[0];
const assemble=vm.runInNewContext(script+'; assemble;');
const orders=zlib.gunzipSync(fs.readFileSync(out+'/spliced/orders.txt.gz')).toString('utf8').trim().split('\n');
let count=0;
for(const line of orders){
  const [id,extra,heading,turns]=line.split(' ');
  const a=assemble(+id);
  if(a.cycle!==turns.slice(a.phase)+turns.slice(0,a.phase))throw Error('Mismatched order '+id);
  const cells=new Map(a.seed.map(([x,y,c])=>[x*4096+y,c]));
  let x=0,y=0,h=0;
  for(const turn of a.cycle){
    const key=x*4096+y,c=cells.get(key)||0;
    if('LLRLRRL'[c]!==turn)throw Error('Mismatched seed '+id);
    cells.set(key,(c+1)%7);
    h=(h+(turn==='L'?3:1))%4;
    x+=[0,1,0,-1][h]; y+=[1,0,-1,0][h];
  }
  if(x!==a.delta[0]||y!==a.delta[1]||h)throw Error('Drift mismatch '+id);
  count++;
}
if(count!==79546)throw Error('Incomplete');
console.log('All '+count+' interactive order IDs, turns and first physical periods checked.');
