(() => {
    "use strict";
    const get=id=>document.getElementById(id+"572");
    const data=JSON.parse(get("data").textContent);
    const select=get("carrier"),slider=get("phase"),svg=get("walk");
    const buttons=[...document.querySelectorAll("[data-order]")];
    const fmt=n=>Number(n).toLocaleString("en-GB");
    const root="data/family-24/period-572/";
    const dx=[0,1,0,-1],dy=[1,0,-1,0],compass=["N","E","S","W"];
    let index,group,poses,url;
    function draw() {
        const i=+slider.value,b=group.first,p=poses[i];
        const points=(a,b)=>poses.slice(a,b+1).map(q=>q.s).join(" ");
        const stroke=(a,b,colour,width)=>'<polyline points="'+points(a,b)+'" stroke="'+colour+'" stroke-width="'+width+'"/>';
        let grid="";
        for(let x=0;x<11;x++)grid+='<path d="M'+(36+x*36)+' 31v288"/>';
        for(let y=0;y<9;y++)grid+='<path d="M36 '+(31+y*36)+'h360"/>';
        const state=i===572?"Period complete":(i<b?"Block 1":"Block 2")+" · "+(group.turns[i]==="R"?"Right":"Left");
        svg.innerHTML='<title>Move '+i+' of 572. '+state+'</title><g stroke="#dae0d7" stroke-width="1">'+grid+
            '</g><g fill="none" stroke-linejoin="round" stroke-linecap="round">'+stroke(0,572,"#bdcac5",4)+
            stroke(0,Math.min(i,b),"#12615e",5)+(i>b?stroke(b,i,"#ae401c",5):"")+
            '</g><circle cx="216" cy="139" r="5" fill="#fffdf7" stroke="#12615e" stroke-width="2"/>'+
            '<g transform="translate('+p.s+') rotate('+90*p.h+')"><circle r="13" fill="#fffdf7" stroke="#192e30" stroke-width="2"/><path d="M0 -10 L8 7 0 4 -8 7Z" fill="#192e30"/></g>';
        svg.setAttribute("aria-label",state+". At ("+p.x+", "+p.y+") facing "+compass[p.h]);
        get("tick").textContent=fmt(i)+" / 572 · "+state;
        get("head").textContent="("+p.x+", "+p.y+") "+compass[p.h];
        slider.setAttribute("aria-valuetext",get("tick").textContent+" "+get("head").textContent);
    }
    function showWord(){
        const r=group.cases[select.selectedIndex];
        const path=root+"Small"+r.rule.length+"x"+r.path;
        get("word").textContent=r.rule;
        get("source").textContent="The proof enters at ("+[r.a,r.b,r.c].join(", ")+") with physical shift ("+r.dx+", "+r.dy+"). "+
            ([r.a,r.b,r.c].join(",")!==group.d.join(",")?"The displayed first block starts "+(572-group.first)+" moves later.":"The displayed first block begins at that clock.");
        const link=(p,s)=>'<a href="'+p+'">'+s+'</a>';
        get("links").innerHTML=[link(path+"/plate.png","Plate"),link(path+".lean","Lean proof"),
            link(path+".txt","Axioms"),link(path+"/trace.csv","Trace"),link(path+"/window.csv","Onset window"),
            link(root+"Bound"+String(index).padStart(2,"0")+".lean","All lengths from "+group.lower)].join(" · ");
        get("facts").innerHTML=[["Path onset",r.path],["Pose onset",r.pose],["Full read",r.full],["Proved from",r.time]].map(([label,num])=>'<div>'+label+'<b>'+fmt(num)+'</b></div>').join("");
        if(url)URL.revokeObjectURL(url);
        url=URL.createObjectURL(new Blob([r.rule+"\n"],{type:"text/plain"}));
        get("save").href=url;
        gateLoad(group.d[2]<=group.e[2]?0:1);
        get("save").download="period-572-"+r.rule.length+"-"+r.path+".txt";
    }
    // The normalised approach is tied to a specific phase of the selected proof.
    const gateSlider=get("gate-phase");
    let route,offset,focus,branch;
    function gateDraw(){
        const i=+gateSlider.value, p=route[i];
        const total=route.length-1;
        const mod=p.fields;
        const labels=group.cells;
        let cells="",path="";
        const X=x=>29+40*(x+5),Y=y=>29+40*(1-y);
        const fill={a:"#9bd6c8",b:"#ffcd99",c:"#b6cafa"};
        const stroke={a:"#165d56",b:"#953c12",c:"#3f53a0"};
        for(let y=1;y>=-5;y--) for(let x=-5;x<=3;x++){
            const key=x+","+y;
            const v=mod[key]||0;
            const l=labels[key]||"";
            const k=y-x;
            const low=[3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5];
            if(!(x>=low[k+6]))continue;
            cells+='<g data-count="'+key+'"><title>('+x+', '+y+') · '+v+' departures'+(l?' · square '+l:'')+'</title>'+
                '<rect x="'+(X(x)-19)+'" y="'+(Y(y)-19)+'" rx="2" width="38" height="38" stroke="'+(stroke[l]||'#bdccc1')+
                '" fill="'+(fill[l]||(v?'#ebeee6':'#fffcf4'))+'"/>'+
                '<text text-anchor="middle" x="'+X(x)+'" y="'+(Y(y)+5)+'" font-size="15" fill="'+(v?'#112e32':'#89998f')+'">'+v+'</text></g>';
        }
        for(let j=0;j<=i;j++)path+=X(route[j].x)+","+Y(route[j].y)+" ";
        const next=route[i+1], direction=next?(next.move==="R"?"Turn right":"Turn left"):"Entrance";
        get("board").innerHTML='<title>Earlier departures for '+focus.join(', ')+'</title>'+cells+
            '<polyline points="'+path+'" stroke="#172e33" opacity=".18" stroke-width="4" fill="none" stroke-linejoin="round"/>'+
            '<g transform="translate('+X(p.x)+' '+Y(p.y)+')"><rect x="-18" y="-18" width="36" height="36" fill="none" stroke="#09252a" stroke-width="3" rx="2"/>'+
            '<path transform="rotate('+(90*p.h)+')" d="M0 -18 L7 -10 L-7 -10Z" fill="#09252a"/></g>';
        get("gate-count").textContent=i+" / "+total+" · "+direction;
        get("gate-head").textContent="("+p.x+", "+p.y+") "+compass[p.h];
        get("gate-clock").textContent="Blank clock "+fmt(offset+i);
        gateSlider.setAttribute("aria-valuetext",get("gate-count").textContent+", "+get("gate-head").textContent);
    }
    function gateLoad(j){
        branch=j;
        const split=j?group.e:group.d;
        focus=split;
        const r=group.cases[select.selectedIndex];
        const phase=+r.a===split[0]&&+r.b===split[1]&&+r.c===split[2]?0:1;
        const info=r.gates[phase];
        const data=group.gates[j];
        offset=+info.clock;
        const state={...data.fields};
        let [x,y]=data.start,h=0;
        route=[{x,y,h,fields:{...state}}];
        for(const move of data.turns){
            const pos=x+","+y;
            state[pos]=(state[pos]||0)+1;
            h=(h+(move==="R"?1:3))%4;
            x+=dx[h];y+=dy[h];
            route.push({x,y,h,move,fields:{...state}});
        }
        for(const [k,b] of [...get("gates").children].entries()){
            b.textContent="("+[group.d,group.e][k].join(", ")+")";
            b.setAttribute("aria-pressed",String(k===j));
        }
        get("gate-title").textContent=data.turns.length+" moves to the entrance";
        get("gate-info").textContent="At move "+fmt(offset)+" this rule reaches ("+info.x+", "+info.y+") facing "+compass[+info.heading]+
            ". In the diagram it starts at ("+data.start.join(", ")+") facing north. It reaches (0, 0) facing east at move "+fmt(info.entrance)+".";
        get("deduct").innerHTML=split.map((v,k)=>'<span class="block-'+k+'">'+("abc"[k])+' = '+v+'</span>').join(" ");
        get("mass").textContent="The protected cells contain "+fmt(Object.values(data.fields).reduce((a,b)=>a+b,0))+
            " earlier departures at the start of this approach.";
        gateSlider.max=data.turns.length;
        gateSlider.value=0;
        gateDraw();
    }
    [...get("gates").children].forEach((btn,j)=>btn.addEventListener("click",()=>gateLoad(j)));
    gateSlider.addEventListener("input",gateDraw);
    for(const btn of get("gate-steps").children)btn.addEventListener("click",()=>{
        const move=btn.dataset.move;
        gateSlider.value=move==="start"?0:move==="finish"?+gateSlider.max:+gateSlider.value+Number(move);
        gateDraw();
    });
    let ruleURL;
    function carry(){
        const input=get("tail"), output=get("encoded"), save=get("download");
        const bits=input.value.toUpperCase().replace(/\s+/g,"");
        const B=+group.lower, size=group.length;
        const source=group.carry;
        const base=source.repeat(Math.ceil(B/source.length)).slice(0,B)+"L".repeat(B);
        const fixed=base.repeat(Math.ceil(size/base.length)).slice(0,size);
        get("prefix").textContent="For ("+group.d.join(", ")+") and its partner, the construction keeps "+size+
            " letters. The corresponding proof reaches its entrance at move "+fmt(group.entry)+
            ". Your free letters are shown in teal. The orange final letter keeps the rule primitive.";
        if(ruleURL){URL.revokeObjectURL(ruleURL);ruleURL=null;}
        const valid=/^[LR]*$/.test(bits);
        input.setAttribute("aria-invalid",String(!valid));
        save.hidden=output.hidden=!valid;
        output.replaceChildren();
        if(!valid){
            get("report").textContent="Use L and R only. Spaces are ignored.";
            return;
        }
        const w=fixed+bits+"L";
        const final=(w+w).indexOf(w,1)===w.length?"L":"R";
        const mark=document.createElement("mark"),last=document.createElement("b");
        mark.textContent=bits;
        last.textContent=final;
        output.append(fixed,mark,last);
        const total=bits.length<=24?fmt(2**bits.length):"2^"+bits.length;
        get("report").textContent=fmt(w.length)+" letters · "+total+" possible "+(bits.length?"words":"word")+" with this many free letters.";
        ruleURL=URL.createObjectURL(new Blob([fixed+bits+final+"\n"],{type:"text/plain"}));
        save.href=ruleURL;
        save.download="order-"+group.d.join("-")+"-"+w.length+".txt";
    }
    function choose(k){
        index=k;
        group=data[k];
        const [a,b,c]=group.d;
        buttons.forEach((btn,j)=>btn.setAttribute("aria-pressed",String(j===k)));
        document.querySelectorAll("[data-line]").forEach(row=>row.classList.toggle("active",+row.dataset.line===k));
        get("pair").textContent="("+group.d.join(", ")+") and ("+group.e.join(", ")+")";
        get("numbers").textContent=group.first+" + "+(572-group.first)+" moves · "+group.cases.length+(group.cases.length===1?" verified rule":" verified rules");
        get("build").href="realisation.html#target-8-"+group.d.join("-");
        select.replaceChildren(...group.cases.map(r=>new Option(r.rule.length+" letters · "+fmt(r.path)+" moves",r.path)));
        select.selectedIndex=0;
        poses=[];
        let x=0,y=0,h=1;
        for(let i=0;i<=572;i++){
            poses.push({x,y,h,s:(216+x*36)+","+(139-y*36)});
            if(i===572)break;
            h=(h+(group.turns[i]==="R"?1:3))%4;
            x+=dx[h];y+=dy[h];
        }
        carry();
        showWord();
        draw();
    }
    function fromURL(){
        const m=/^#pick-([0-9]|[1-6][0-9])$/.exec(location.hash);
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
    get("tail").addEventListener("input",carry);
    get("carry").hidden=false;
    get("approach").hidden=false;
    choose(66);
    get("lab").hidden=false;
    fromURL();
})();
