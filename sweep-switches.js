const A=sweepPairs;
const el=id=>document.getElementById(id), fmt=i=>i.toLocaleString("en-GB"), esc=n=>n>0?"+"+n:n
const changed=A.filter(a=>a[1]=='changed').length,same=A.filter(a=>a[1]=='same').length,expanding=A.filter(a=>a[1]=="expanding").length,openCount=A.length-same-changed-expanding
if(!openCount)el("filter").querySelector('[value=open]').remove()
el("facts").innerHTML=[[changed,"Changed order"],[same,"Same order"],[expanding,"Expanding"],[openCount,"Open"]].map(x=>'<span><b>'+x[0]+'</b>'+x[1]+'</span>').join("")
const select=el("item")
function list(){
 const f=el("filter").value
 const opts=A.map((a,i)=>[a,i]).filter(([a])=>f=="all"||a[1]==f||(f=="tie"&&a[1]=="changed"&&a[8][1].length==a[9][1].length)||(f=="different"&&a[1]=="same"&&(a[8][2]!=a[9][2]||a[8][3]!=a[9][3])))
 select.innerHTML=opts.map(([a,i])=>'<option value="'+i+'">'+a[0]+'</option>').join("")
 show()
}
function show(){
 const a=A[Number(select.value)]
 const [w,kind,c,t,on,e,end,k,one,two,stage,x,y,extra]=a
 el("pos").textContent=(select.selectedIndex+1)+" / "+select.options.length
 el("status").textContent=(kind=="changed"?"Different order":kind=="same"?"Same order":kind=="expanding"?"Expanding walk":"Open")+" · "+(stage=="edits"?"first test":"extended follow-up")
 el("explain").textContent="After "+fmt(t-1)+" moves the walker reads colour "+c+" at ("+x+", "+y+"). We switch "+w[c]+" to "+e[c]+". After "+fmt(t)+" moves the original path never again reads a colour at or above "+k+". Its first translating position occurs at move "+fmt(on)+"."
 function draw(id,title,text,trace){
  const target=el(id)
  let content="<h2>"+title+"</h2><code>"+text.slice(0,c)+"<mark>"+text[c]+"</mark>"+text.slice(c+1)+"</code>"
  if(!trace){
   const tr=extra.triangles,xy=tr?tr.flat():extra.samples
   const extent=Math.max(1,...xy.flat().map(Math.abs)),u=125/extent
   const xy0=([x,y])=>[230+u*x,150-u*y]
   let svg='<svg role="img" viewBox="0 0 460 300" aria-label="'+(tr?'Expansion sectors':'Sampled head positions')+'"><path d="M80 150H380M230 0V300" stroke="#a1afad"/>'
   if(tr)for(const [p,q] of tr)svg+='<path d="M230 150L'+xy0(p)+'L'+xy0(q)+'Z" fill="#da825b" fill-opacity=".42" stroke="#a44c20" stroke-width="1"/>'
   else for(const [i,p] of xy.entries()){
     const [X,Y]=xy0(p)
     svg+='<circle cx="'+X+'" cy="'+Y+'" r="4" fill="#a44c20" fill-opacity="'+(.25+.75*(i+1)/xy.length)+'"/>'
   }
   target.innerHTML=content+svg+'<circle cx="230" cy="150" r="4" fill="#142f33"/></svg>'+(tr?'<b>Limiting discovery rate '+extra.rate+'</b><p>Scaled expansion sectors from the verified schedule. The dot marks the origin. Distances are divided by block count.</p>':'<b>'+fmt(extra.area)+' sites through move '+fmt(end)+'</b><p>Positions every 100 million moves and at the stop. Later samples are darker. No infinite outcome established.</p>')
   return
  }
  let [h,s,dx,dy]=trace,p=s.length,pts=[[0,0]],u=0,v=0
  for(let turn of s.repeat(4)){
   h=(h+(turn=="R"?1:3))%4
   u+=[0,1,0,-1][h];v+=[-1,0,1,0][h];pts.push([u,v])
  }
  const px=pts.map(r=>r[0]),py=pts.map(r=>r[1])
  const left=Math.min(...px),top=Math.min(...py),r=Math.max(...px),b=Math.max(...py)
  const unit=Math.min(424/(r-left),266/(b-top)),ox=230-unit*(r+left)/2,oy=149-unit*(b+top)/2
  const pt=i=>[ox+unit*pts[i][0],oy+unit*pts[i][1]]
  const path=(i,j,ink,width)=>'<path d="M'+pts.slice(i,j+1).map((_,a)=>pt(i+a).join(',')).join('L')+'" fill="none" stroke="'+ink+'" stroke-linecap="round" stroke-linejoin="round" stroke-width="'+width+'"/>'
  const dot=(i,rad,tone,edge)=>'<circle cx="'+pt(i)[0]+'" cy="'+pt(i)[1]+'" r="'+rad+'" fill="'+tone+'" stroke-width="2" stroke="'+edge+'"/>'
  const f=Math.floor(el("phase").value*p/1000)
  content+='<svg viewBox="0 0 460 298" role="img" aria-label="'+title+', four periods of '+p+' moves">'+path(p,p*4,'#b9cacf',1.8)+path(0,p,'var(--ink)',2.3)+dot(0,5,'white','var(--ink)')+dot(p,4,'var(--ink)','var(--ink)')+(f?dot(f,5.5,'#efac30','#362a0c'):"")+'</svg>'
  target.innerHTML=content+'<b>Period '+fmt(p)+' · drift ('+esc(dx)+', '+esc(dy)+')</b><div class=details>Step '+fmt(f)+' of '+fmt(p)+(f==p?' · period ends':' · next turn '+s[f])+'</div>'
 }
 draw("old","Original from blank",w,one);draw("newpath","Switched on the existing board",e,two)
}
el('filter').onchange=list;select.onchange=show;el('phase').oninput=show
function step(i){select.selectedIndex=(select.selectedIndex+i+select.options.length)%select.options.length;show()}
el('back').onclick=()=>step(-1);el('next').onclick=()=>step(1)
list()
