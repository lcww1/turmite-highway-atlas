const sets=sweepClocks
const $=id=>document.getElementById(id), fmt=n=>n.toLocaleString('en-GB')
const c=$('overview'),ctx=c.getContext('2d'),s=$('step'),bg=document.createElement('canvas')
let A,hi,lo,high,offset
const xof=i=>Math.round(2+1795*i/(A.length-1)),yof=z=>Math.round(17+200*(high-z)/(high-lo))
function loadPanel(k,pos){
 A=sets[k]
 offset=k?116105:98395
 $('first').setAttribute('aria-pressed',String(!k))
 $('later').setAttribute('aria-pressed',String(!!k))
 $('xstart').textContent=fmt(offset)
 $('xend').textContent=fmt(offset+A.length-1)
 $('explanation').textContent=k?'Blue marks fall outside both choices. Green and orange still show the shorter and longer choice. The single forecast is scored separately, with just one hit at column 116,586.':'Each mark shows an observed duration. Green marks take the shorter option and orange marks the longer option. The single forecast selected the right one every time, including 1,831 longer jumps.'
 s.max=A.length-1;s.value=pos
 lo=Math.min(...A.map(r=>r[2]));high=Math.max(...A.map(r=>r[2]))
 $('ceiling').textContent=fmt(high);$('base').textContent=fmt(lo)
 bg.width=c.width;bg.height=c.height
 const g=bg.getContext('2d')
 hi=[]
 for(let j=0;j<3;j++){
   g.fillStyle=['#086a61','#b34a1a','#4352b3'][j]
   for(let i=0;i<A.length;i++){
     let [a,b,z]=A[i]
     const v=z-a===16*49152?0:z-a===20*49152?1:2
     if(v===j){g.fillRect(xof(i),yof(z),2,3);if(v===1)hi.push(i)}
   }
 }
 show()
}
function show(){
 const i=+s.value,x=i+offset,[a,b,z]=A[i],expect=3*a-2*b,err=Math.abs(z-expect)
 $('move').textContent='Column '+fmt(x)
 $('forecast').textContent=fmt(expect)
 $('actual').textContent=fmt(z)
 $('error').textContent=fmt(err)
 $('error').style.color=err?'#a44115':'#00675c'
 $('calculation').textContent='3 × '+fmt(a)+' − 2 × '+fmt(b)+' = '+fmt(expect)+' moves'
 const choice=z-a===16*49152?0:z-a===20*49152?1:2
 $('choice').textContent='Two choices · '+fmt(a+786432)+' or '+fmt(a+983040)+' · '+['shorter matches','longer matches','both miss'][choice]
 $('choice').style.color=['#00675c','#a44115','#4352b3'][choice]
 s.setAttribute('aria-valuetext',fmt(x))
 $('prev').disabled=i===0;$('next').disabled=i===A.length-1
 ctx.clearRect(0,0,c.width,c.height);ctx.drawImage(bg,0,0)
 const pixel=1800/Math.max(c.clientWidth,1)
 ctx.fillStyle='#102f33';ctx.fillRect(xof(i)-pixel,0,2*pixel,236)
 ctx.beginPath();ctx.ellipse(xof(i),yof(z),5*pixel,10,0,0,Math.PI*2);ctx.fill()
 ctx.strokeStyle='white';ctx.lineWidth=4;ctx.stroke()
}
s.oninput=show
$('prev').onclick=()=>{s.value=+s.value-1;show()}
$('next').onclick=()=>{s.value=+s.value+1;show()}
$('jump').onclick=()=>{s.value=hi.find(i=>i>+s.value)??hi[0];show()}
c.onclick=e=>{s.value=Math.round((e.clientX-c.getBoundingClientRect().left)*(A.length-1)/c.clientWidth);show()}
$('first').onclick=()=>loadPanel(0,8)
$('later').onclick=()=>loadPanel(1,0)
$('break').onclick=()=>loadPanel(1,19503)
window.addEventListener('resize',show)
loadPanel(0,8)
