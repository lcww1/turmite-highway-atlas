// Both panels take literal unit steps. Zero colour and first arrival are separate.
(() => {
  const records = new Map(), panels = [document.getElementById('blank-walk'),document.getElementById('paint-walk')];
  const span=3072, origin=1400, start=origin*span+origin;
  const advance=[span,1,-span,-1], turns=[3,3,1,3,1,1,3];
  const key=(x,y)=>start+x+y*span;
  function orbit(painted,n) {
    const field=new Uint8Array(span*span), seen=new Uint8Array(span*span);
    if (painted) for (const [x,y,c] of sweepSeed) field[key(x,y)]=c;
    let a=0,b=0,h=0,i=start,area=1;
    seen[i]=1;
    for(let t=0;t<n;t++) {
      const c=field[i];
      field[i]=(c+1)%7;
      h=(h+turns[c])&3;
      i+=advance[h];
      if(!seen[i]){
        area++; seen[i]=1;
        const x=i%span-origin,y=Math.floor(i/span)-origin;
        if(x<=-origin || x>=span-origin-1 || y<=-origin || y>=span-origin-1) throw Error('Trace outside view');
      }
    }
    return {seen,area,h,x:i%span-origin,y:Math.floor(i/span)-origin};
  }
  function render(n) {
    const frame=sweepChecks.filter(r=>r[0]===n);
    const left=Math.min(-7,...frame.map(r=>r[6])),right=Math.max(1,...frame.map(r=>r[7]));
    const low=Math.min(-11,...frame.map(r=>r[8])),high=Math.max(1,...frame.map(r=>r[9]));
    const scale=Math.min(755/(1+right-left),565/(1+high-low));
    const X=x=>400+scale*(x-(left+right)/2),Y=y=>305-scale*(y-(low+high)/2);
    const pair=[];
    for (const [_,which,a,b,d,count,xmin,xmax,ymin,ymax] of frame) {
      const {seen,area,x,y,h}=orbit(which,n);
      if(area!==count || a!==x || b!==y || d!==h) throw Error('Independent physical sample disagrees');
      const ctx=panels[which].getContext('2d');
      ctx.fillStyle='#f3f6f4';ctx.fillRect(0,0,800,610);
      if(!n && which){
        for (const [u,v,c] of sweepSeed){
          ctx.fillStyle='#edc4a5';ctx.fillRect(X(u)-.46*scale,Y(v)-.46*scale,.92*scale,.92*scale);
          ctx.fillStyle='#692e0f';ctx.font='24px monospace';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(c,X(u),Y(v));
        }
      }
      ctx.fillStyle='#00665c';
      let drawn=0;
      for(let v=ymin;v<=ymax;v++){
        let row=key(xmin,v),yt=Y(v);
        for(let u=xmin;u<=xmax;u++,row++){
          if (!seen[row]) continue;
          drawn++;
          const size=Math.max(1,scale);
          ctx.fillRect(Math.floor(X(u)-size/2),Math.floor(yt-size/2),Math.ceil(size),Math.ceil(size));
        }
      }
      if(drawn!==area) throw Error('Bounding box does not cover the trace');
      ctx.fillStyle='#c34b1b';ctx.strokeStyle='#fff';ctx.lineWidth=3;
      ctx.beginPath();ctx.arc(X(x),Y(y),8,0,Math.PI*2);ctx.fill();ctx.stroke();
      pair.push([ctx.getImageData(0,0,800,610),area,x,y]);
    }
    records.set(n,pair);
  }
  function change(n){
    if(!records.has(n)) render(n);
    records.get(n).forEach(([image,area,x,y],i)=>{
      panels[i].getContext('2d').putImageData(image,0,0);
      const label=area.toLocaleString('en-GB')+(area===1?' site':' sites')+' · head at ('+x+', '+y+')';
      document.getElementById('caption-'+i).textContent=label;
      panels[i].setAttribute('aria-label',(i?'Prepared':'Blank')+' grid after '+n+' moves, '+label);
    });
    document.querySelectorAll('[data-clock]').forEach(b=>b.setAttribute('aria-pressed',String(+b.dataset.clock===n)));
    document.getElementById('seed-note').textContent=n===0?'The numbers show the 49 initial nonzero colours. Each head starts at the origin facing north.':'Both views use the same scale. Green marks sites reached by the head, including the starting point. Orange marks the current position.';
  }
  document.querySelectorAll('[data-clock]').forEach(b=>b.onclick=()=>change(+b.dataset.clock));
  change(65536);
})();
