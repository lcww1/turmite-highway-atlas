(() => {
    "use strict";
    const get=id=>document.getElementById(id+"412");
    const data=JSON.parse(get("data").textContent);
    const select=get("carrier"),slider=get("phase"),svg=get("walk");
    const buttons=[...document.querySelectorAll("[data-order]")];
    const fmt=n=>Number(n).toLocaleString("en-GB");
    const root="data/family-24/period-412/";
    const dx=[0,1,0,-1],dy=[1,0,-1,0],compass=["N","E","S","W"];
    let index,group,poses,url;
    function draw() {
        const i=+slider.value,b=group.first,p=poses[i];
        const points=(a,b)=>poses.slice(a,b+1).map(q=>q.s).join(" ");
        const stroke=(a,b,colour,width)=>'<polyline points="'+points(a,b)+'" stroke="'+colour+'" stroke-width="'+width+'"/>';
        let grid="";
        for(let x=0;x<11;x++)grid+='<path d="M'+(36+x*36)+' 31v288"/>';
        for(let y=0;y<9;y++)grid+='<path d="M36 '+(31+y*36)+'h360"/>';
        const state=i===412?"Period complete":(i<b?"Block 1":"Block 2")+" · "+(group.turns[i]==="R"?"Right":"Left");
        svg.innerHTML='<title>Move '+i+' of 412. '+state+'</title><g stroke="#dae0d7" stroke-width="1">'+grid+
            '</g><g fill="none" stroke-linejoin="round" stroke-linecap="round">'+stroke(0,412,"#bdcac5",4)+
            stroke(0,Math.min(i,b),"#12615e",5)+(i>b?stroke(b,i,"#ae401c",5):"")+
            '</g><circle cx="216" cy="139" r="5" fill="#fffdf7" stroke="#12615e" stroke-width="2"/>'+
            '<g transform="translate('+p.s+') rotate('+90*p.h+')"><circle r="13" fill="#fffdf7" stroke="#192e30" stroke-width="2"/><path d="M0 -10 L8 7 0 4 -8 7Z" fill="#192e30"/></g>';
        svg.setAttribute("aria-label",state+". At ("+p.x+", "+p.y+") facing "+compass[p.h]);
        get("tick").textContent=fmt(i)+" / 412 · "+state;
        get("head").textContent="("+p.x+", "+p.y+") "+compass[p.h];
        slider.setAttribute("aria-valuetext",get("tick").textContent+" "+get("head").textContent);
    }
    function showWord(){
        const r=group.cases[select.selectedIndex];
        const path=root+"Small"+r.rule.length+"x"+r.path;
        get("word").textContent=r.rule;
        get("source").textContent="The proof enters at ("+[r.a,r.b,r.c].join(", ")+") with physical shift ("+r.dx+", "+r.dy+"). "+
            (+r.a?"The displayed first block starts "+(412-group.first)+" moves later.":"The displayed first block begins at that clock.");
        const link=(p,s)=>'<a href="'+p+'">'+s+'</a>';
        get("links").innerHTML=[link(path+"/plate.png","Plate"),link(path+".lean","Lean proof"),
            link(path+".txt","Axioms"),link(path+"/trace.csv","Trace"),link(path+"/window.csv","Onset window"),
            link(root+"Bound"+String(index).padStart(2,"0")+".lean","All lengths from "+group.lower)].join(" · ");
        get("facts").innerHTML=[["Path onset",r.path],["Pose onset",r.pose],["Full read",r.full],["Proved from",r.time]].map(([label,num])=>'<div>'+label+'<b>'+fmt(num)+'</b></div>').join("");
        if(url)URL.revokeObjectURL(url);
        url=URL.createObjectURL(new Blob([r.rule+"\n"],{type:"text/plain"}));
        get("save").href=url;
        get("save").download="period-412-"+r.rule.length+"-"+r.path+".txt";
    }
    function choose(k){
        index=k;
        group=data[k];
        const b=Math.floor(k/5),c=k%5;
        buttons.forEach((btn,j)=>btn.setAttribute("aria-pressed",String(j===k)));
        document.querySelectorAll("[data-line]").forEach(row=>row.classList.toggle("active",+row.dataset.line===k));
        get("pair").textContent="(0, "+b+", "+c+") and (1, "+(2-b)+", "+(4-c)+")";
        get("numbers").textContent=group.first+" + "+(412-group.first)+" moves · "+group.cases.length+" verified rules";
        get("build").href="realisation.html#target-6-0-"+b+"-"+c;
        select.replaceChildren(...group.cases.map(r=>new Option(r.rule.length+" letters · "+fmt(r.path)+" moves",r.path)));
        select.selectedIndex=0;
        poses=[];
        let x=0,y=0,h=1;
        for(let i=0;i<=412;i++){
            poses.push({x,y,h,s:(216+x*36)+","+(139-y*36)});
            if(i===412)break;
            h=(h+(group.turns[i]==="R"?1:3))%4;
            x+=dx[h];y+=dy[h];
        }
        showWord();
        draw();
    }
    function fromURL(){
        const m=/^#pick-([0-9]|1[0-4])$/.exec(location.hash);
        if(m){
            choose(+m[1]);
            get("lab").scrollIntoView();
        }
    }
    for (const btn of buttons)btn.addEventListener("click",()=>{
        const k=+btn.dataset.order;
        choose(k);
        history.replaceState(null,"","#pick-"+k);
    });
    for(const a of document.querySelectorAll('a[href^="#pick-"]'))a.addEventListener("click",e=>{
        if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey)return;
        if(location.hash===a.hash){e.preventDefault();fromURL();}
    });
    for(const btn of get("steps").querySelectorAll("button"))btn.addEventListener("click",()=>{
        const op=btn.dataset.go;
        slider.value=op==="boundary"?group.first:op==="back"?+slider.value-1:op==="next"?+slider.value+1:+op;
        draw();
    });
    slider.addEventListener("input",draw);
    select.addEventListener("change",showWord);
    window.addEventListener("hashchange",fromURL);
    choose(2);
    get("lab").hidden=false;
    fromURL();
})();
