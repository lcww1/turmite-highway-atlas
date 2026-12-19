(() => {
    "use strict";
    const ref=document.getElementById("lab1292")?17:document.getElementById("lab1212")?16:document.getElementById("lab1132")?15:document.getElementById("lab1052")?14:document.getElementById("lab972")?13:document.getElementById("lab892")?12:document.getElementById("lab812")?11:document.getElementById("lab732")?10:document.getElementById("lab652")?9:8;
    const period=80*ref-68;
    const get=id=>document.getElementById(id+period);
    const data=JSON.parse(get("data").textContent);
    const select=get("carrier"),slider=get("phase"),svg=get("walk");
    const buttons=[...document.querySelectorAll("[data-order]")];
    const fmt=n=>Number(n).toLocaleString("en-GB");
    const archive=ref>=17?(document.querySelector('meta[name="atlas-archive"]')?.content||""):"";
    const root=archive+"data/family-24/period-"+period+"/";
    const dx=[0,1,0,-1],dy=[1,0,-1,0],compass=["N","E","S","W"];
    let index,group,poses,url;
    function draw() {
        const i=+slider.value,b=group.first,p=poses[i];
        const points=(a,b)=>poses.slice(a,b+1).map(q=>q.s).join(" ");
        const stroke=(a,b,colour,width)=>'<polyline points="'+points(a,b)+'" stroke="'+colour+'" stroke-width="'+width+'"/>';
        let grid="";
        for(let x=0;x<11;x++)grid+='<path d="M'+(36+x*36)+' 31v288"/>';
        for(let y=0;y<9;y++)grid+='<path d="M36 '+(31+y*36)+'h360"/>';
        const state=i===period?"Period complete":(i<b?"Block 1":"Block 2")+" · "+(group.turns[i]==="R"?"Right":"Left");
        svg.innerHTML='<title>Move '+i+' of '+period+'. '+state+'</title><g stroke="#dae0d7" stroke-width="1">'+grid+
            '</g><g fill="none" stroke-linejoin="round" stroke-linecap="round">'+stroke(0,period,"#bdcac5",4)+
            stroke(0,Math.min(i,b),"#12615e",5)+(i>b?stroke(b,i,"#ae401c",5):"")+
            '</g><circle cx="216" cy="139" r="5" fill="#fffdf7" stroke="#12615e" stroke-width="2"/>'+
            '<g transform="translate('+p.s+') rotate('+90*p.h+')"><circle r="13" fill="#fffdf7" stroke="#192e30" stroke-width="2"/><path d="M0 -10 L8 7 0 4 -8 7Z" fill="#192e30"/></g>';
        svg.setAttribute("aria-label",state+". At ("+p.x+", "+p.y+") facing "+compass[p.h]);
        get("tick").textContent=fmt(i)+" / "+period+" · "+state;
        get("head").textContent="("+p.x+", "+p.y+") "+compass[p.h];
        slider.setAttribute("aria-valuetext",get("tick").textContent+" "+get("head").textContent);
    }
    function showWord(){
        const r=group.cases[select.selectedIndex];
        const path=archive+r.folder+"/"+(r.module||"Small"+r.rule.length+"x"+r.path);
        get("word").textContent=r.rule;
        get("source").textContent="The proof enters at ("+[r.a,r.b,r.c].join(", ")+") with physical shift ("+r.dx+", "+r.dy+"). "+
            ([r.a,r.b,r.c].join(",")!==group.d.join(",")?"The displayed first block starts "+(period-group.first)+" moves later.":"The displayed first block begins at that clock.");
        if(ref===10||ref>=13)get("source").textContent+=(group.fresh?" New in v1.47.0.":"")+" This approach works at "+group.shortest+" letters and at every length from "+group.fromLength+".";
        const link=(p,s)=>'<a href="'+p+'">'+s+'</a>';
        get("links").innerHTML=[link(path+"/plate.png","Plate"),link(path+".lean","Lean proof"),
            link(path+".txt","Axioms"),link(path+"/trace.csv","Trace"),link(path+"/window.csv","Onset window"),
            ref===17?link(root+"All1292.lean","All orders from "+Math.max(...data.map(x=>x.fromLength))):ref===16?link(root+"All1212.lean","All orders from "+Math.max(...data.map(x=>x.fromLength))):ref===15?link(root+"All1132.lean","All orders from "+Math.max(...data.map(x=>x.fromLength))):ref===14?link(root+"All1052.lean","All orders from 335"):ref===13?link(root+"All972.lean","All orders from 336"):ref===12?link(root+"All892.lean","All orders from 216"):ref===11?link(root+"All812.lean","All orders from 192"):ref===10&&index===75?link("data/family-24/central-732/Direct10.lean","All lengths from 173"):link((ref===10?r.folder+"/":root)+"Bound"+String(index).padStart(2,"0")+".lean","All lengths from "+group.lower)].join(" · ");
        get("facts").innerHTML=[["Path onset",r.path],["Pose onset",r.pose],["Full read",r.full],["Proved from",r.time]].map(([label,num])=>'<div>'+label+'<b>'+fmt(num)+'</b></div>').join("");
        if(url)URL.revokeObjectURL(url);
        url=URL.createObjectURL(new Blob([r.rule+"\n"],{type:"text/plain"}));
        get("save").href=url;
        if(ref===12)clock892(true);
        if(ref>=11){
            const [f,j,v,s,g]=r.boundary;
            get("flow").innerHTML=[["F entries",f],["Visits at J",j],["J to V",v-s],["G entries",g]].map(([label,num])=>'<div>'+label+'<b>'+fmt(num)+'</b></div>').join("");
            get("flow-note").textContent="Order "+index+" · "+r.rule.length+" letters. V receives "+s+" moves from the north and "+(v-s)+" from the south. "+(ref===13?"The two inlets receive "+f+" and "+g+" entries.":ref===12?(f===13?"F gains two entries. G stays at eleven.":"Both inlet counts are eleven."):f===12?"F gains two entries. G stays at ten.":j===28?"J has 19 extra visits and still sends only nine moves north.":"Both inlet counts are ten.");
            get("source").textContent+=" This rule gives all lengths from "+r.threshold+".";
        }
        loadTrips(r);
        gateLoad(group.d[2]<=group.e[2]?0:1);
        get("save").download="period-"+period+"-"+r.rule.length+"-"+r.path+".txt";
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
    // Observe only visits inside the protected region. Every entry
    // starts a deterministic segment using the forced prefix.
    const field=document.getElementById.bind(document);
    const trip=field("trip-position");
    const ports={A:[-5,0,0],B:[-4,-3,0],C:[-4,-2,1],D:[-3,-4,0],
        E:[-2,-5,0],F:[-1,-5,3],G:[0,-4,3],H:[2,-3,0]};
    const low=[3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5];
    const inside=(x,y)=>x>=low[y-x+6];
    let prescribed,real,comparison,firstDifference,tripURL;
    function project(calls){
        const g={},steps=[{total:0,g:{},path:[]}];
        let total=0;
        for(const name of calls){
            let [x,y,h]=ports[name];
            const path=[[x,y]];
            while(inside(x,y)){
                const cell=x+","+y,rank=g[cell]||0;
                if(rank>=6*ref-3)throw Error("Unexpected free departure");
                h=(h+(rank%ref===ref-2?1:3))%4;
                g[cell]=rank+1;
                total++;
                x+=dx[h];y+=dy[h];
                path.push([x,y]);
            }
            steps.push({name,total,g:{...g},path,exit:[x,y,h]});
        }
        return steps;
    }
    function panel(id,steps,i){
        const state=steps[i],g=state.g;
        const X=x=>21+34*(x+6),Y=y=>19+34*(2-y);
        const paint={a:"#9bd6c8",b:"#ffcd99",c:"#b6cafa"};
        let cells="";
        for(let y=1;y>=-5;y--)for(let x=-5;x<=3;x++){
            if(!inside(x,y))continue;
            const k=x+","+y,v=g[k]||0;
            const fill=paint[group.cells[k]]||(v?"#d8e8e1":"#fffef9");
            cells+='<g data-visit="'+k+'"><title>('+x+', '+y+') · '+v+' departures</title>'+
                '<rect x="'+(X(x)-16)+'" y="'+(Y(y)-16)+'" width="32" height="32" rx="2" fill="'+fill+'" stroke="#abbfb7"/>'+
                '<text x="'+X(x)+'" y="'+(Y(y)+5)+'" text-anchor="middle" fill="'+(v?'#142e2d':'#72817e')+'">'+v+'</text></g>';
        }
        for(const [name,[x,y,h]] of Object.entries(ports)){
            const cx=X(x-dx[h]),cy=Y(y-dy[h]),active=name===state.name;
            const exit=i&&state.exit[0]===x-dx[h]&&state.exit[1]===y-dy[h];
            cells+='<g><circle cx="'+cx+'" cy="'+cy+'" r="11" fill="'+(active?'#155a5e':'#f1efe4')+'" stroke="'+(exit?'#ac4315':'#b7bda9')+'" stroke-width="'+(exit?3:1)+'"/>'+
              '<text x="'+cx+'" y="'+(cy+4)+'" text-anchor="middle" font-size="12" fill="'+(active?'#fff':'#445958')+'">'+name+'</text></g>';
        }
        const points=state.path.map(([x,y])=>X(x)+","+Y(y)).join(" ");
        const inlet=state.path[0];
        let path="";
        if(i){
            path='<polyline points="'+points+'" fill="none" stroke="#ac4315" stroke-width="3" opacity=".62" stroke-linejoin="round"/>'+
                '<circle r="14" cx="'+X(inlet[0])+'" cy="'+Y(inlet[1])+'" fill="none" stroke="#0e514e" stroke-width="3"/>'+
                '<circle r="5" cx="'+(X(state.exit[0])-.32*34*dx[state.exit[2]])+'" cy="'+(Y(state.exit[1])+.32*34*dy[state.exit[2]])+'" fill="#ac4315"/>';
        }
        field(id).innerHTML='<title>'+state.total+' departures in '+i+' trips</title>'+cells+path;
        let note="No protected departures yet.";
        if(i){
            const k=state.path.length-1;
            const clock=id==="actual"&&comparison.clocks.length?" · entry at move "+fmt(comparison.clocks[i-1]):"";
            note="Inlet "+state.name+" · "+k+(k===1?" move":" moves")+clock+". Total "+fmt(state.total)+".";
        }
        field(id+"-result").textContent=note;
    }
    function displayTrips(){
        const pos=Number(trip.value),i=Math.min(pos,prescribed.length-1),j=Math.min(pos,real.length-1);
        panel("ideal",prescribed,i);
        panel("actual",real,j);
        const a=prescribed[i].g,b=real[j].g;
        const n=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>a[k]!==b[k]).length;
        const tally="Trip "+pos+" of "+trip.max+" · "+(n?n+(n===1?" count differs":" counts differ"):"All counts agree");
        field("trip-caption").textContent=tally;
        trip.setAttribute("aria-valuetext",tally);
    }
    function loadTrips(r){
        comparison=r.visits;
        if(ref>=10){
            const code=field("alternatives").value;
            comparison={...comparison,proposed:(r.programs||group.programs)[code]};
            field("alternative-proof").href="data/family-24/period-732/Ports"+code+".lean";
            field("compared").textContent=r.rule?"From blank":"Standard interior plan";
        }
        const rs=comparison;
        prescribed=project(rs.proposed);
        real=project(rs.observed);

        const f=[...rs.proposed].findIndex((s,i)=>s!==rs.observed[i]);
        firstDifference=f<0?0:f+1;
        trip.max=Math.max(prescribed.length,real.length)-1;
        trip.value=ref>=10?trip.max:firstDifference||Math.round(+trip.max*.7);
        field("trip-keys").querySelector('[data-trip="compare"]').disabled=!firstDifference;
        field("trip-about").textContent="For ("+rs.split.join(", ")+"), both routes build the same target in "+trip.max+
          " trips through the region. Compare the order proved in Lean with the actual history of the selected rule.";
        field("trip-verdict").textContent=firstDifference?
          "The first different inlet is at trip "+firstDifference+". "+(rs.samePairs?
          "Each inlet and exit pair occurs equally often on both sides.":
          "The pairings change. The individual inlet and exit totals still agree."):"Both inlet sequences agree throughout.";
        if(ref===10){
            field("trip-about").textContent="The target is ("+group.split.join(", ")+"). The selected plan uses "+trip.max+" trips and the comparison uses "+(real.length-1)+". The shorter plan stops when it finishes.";
            field("trip-verdict").textContent="Each route takes "+fmt(real.at(-1).total)+" protected moves. "+(r.rule?"The blank orbit enters F and G nine times each.":"Both sides use prescribed returns. A blank route is still unknown.");
        }
        if(ref>=11){
            const [f,j,v,s,g]=r.boundary;
            field("trip-about").textContent="The target is ("+rs.split.join(", ")+"). The selected plan uses "+(prescribed.length-1)+" trips and the blank rule uses "+(real.length-1)+".";
            field("trip-verdict").textContent="Both routes take "+fmt(real.at(-1).total)+" protected moves. The blank walker enters F "+f+" times and G "+g+" times.";
        }
        if(ref===9 && prescribed.length!==real.length){
            field("trip-about").textContent="This blank orbit takes 99 trips. It enters F ten times and G eight times. The 97-trip plan uses each inlet eight times.";
            field("trip-verdict").textContent="The left panel stops after trip 97. At trip 99 both routes have made "+real.at(-1).total+" interior departures and all protected counts agree.";
        }
        if(tripURL)URL.revokeObjectURL(tripURL);
        tripURL=URL.createObjectURL(new Blob([JSON.stringify({reference:ref,rule:r.rule,ports,
            headings:compass,...rs},null,2)+"\n"],{type:"application/json"}));
        field("trip-json").href=tripURL;
        field("trip-json").download="boundary-"+ref+"-"+index+"-"+r.path+".json";
        field("boundary").hidden=false;
        displayTrips();
    }
    trip.addEventListener("input",displayTrips);
    for(const button of field("trip-keys").children)button.addEventListener("click",()=>{
        const op=button.dataset.trip;
        trip.value=op==="start"?0:op==="end"?trip.max:op==="compare"?firstDifference:+trip.value+Number(op);
        displayTrips();
    });

    function tenTrips(){
        loadTrips(group.cases[0]||{path:"plan",visits:{observed:group.programs["00"],split:group.split,clocks:[]}});
    }
    if(ref>=11)field("alternatives").addEventListener("change",()=>loadTrips(group.cases[select.selectedIndex]));
    if(ref===10)field("alternatives").addEventListener("change",tenTrips);
    function choose(k){
        index=k;
        group=data[k];
        const [a,b,c]=group.d;
        buttons.forEach((btn,j)=>btn.setAttribute("aria-pressed",String(j===k)));
        document.querySelectorAll("[data-line]").forEach(row=>row.classList.toggle("active",+row.dataset.line===k));
        get("pair").textContent="("+group.d.join(", ")+") and ("+group.e.join(", ")+")";
        get("numbers").textContent=group.first+" + "+(period-group.first)+" moves · "+group.cases.length+(group.cases.length===1?" verified rule":" verified rules");
        get("build").href="realisation.html#target-"+ref+"-"+group.d.join("-");
        select.replaceChildren(...group.cases.map(r=>new Option(r.rule.length+" letters · "+fmt(r.path)+" moves"+(ref>=11&&r.module.startsWith("Supply")?" · extra":"")+(ref===9&&r.visits.observed.length===99?" · F × 10":""),r.path)));
        select.selectedIndex=0;
        poses=[];
        let x=0,y=0,h=1;
        for(let i=0;i<=period;i++){
            poses.push({x,y,h,s:(216+x*36)+","+(139-y*36)});
            if(i===period)break;
            h=(h+(group.turns[i]==="R"?1:3))%4;
            x+=dx[h];y+=dy[h];
        }
        if(ref===10){
            const open=!group.cases.length;
            for(const key of ["choices","facts","links","carry","approach"])get(key).hidden=open;

            if(open){
                get("source").textContent="Order "+index+" has a known traversal and four seeded preparations. No blank certificate has been found.";
                tenTrips();
                draw();
                return;
            }
        }
        carry();
        showWord();
        draw();
    }
    function fromURL(){
        const m=/^#pick-([0-9]|[1-9][0-9]|[1-5][0-9][0-9])$/.exec(location.hash);
        if(m && +m[1]<data.length){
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
    if(ref===11){
        function clocks(){
            const n=+get("size").value,first=268*n-231,right=288*n-235,left=372*n-279;
            get("value").value=n;
            const p=151+284*(right-first)/(left-first);
            get("fork").innerHTML='<title>Read times from blank for reference '+n+'</title>'+
              '<path d="M18 79H126" stroke="#324749" stroke-width="3"/>'+
              '<path d="M126 79Q148 79 155 38H434" stroke="#156060" fill="none" stroke-width="4"/>'+
              '<path d="M126 79Q148 79 155 120H'+p+'" stroke="#a0401b" fill="none" stroke-width="4"/>'+
              '<circle cx="126" cy="79" r="6" fill="#324749"/><circle cx="434" cy="38" r="6" fill="#156060"/>'+
              '<circle cx="'+p+'" cy="120" r="6" fill="#a0401b"/>'+
              '<g font-size="20" font-family="system-ui,sans-serif">'+
              '<text x="14" y="48" fill="#203d41">First read</text><text x="14" y="71" fill="#203d41">'+fmt(first)+'</text>'+
              '<text x="170" y="27" fill="#155a5e">L · west</text><text x="434" y="67" text-anchor="middle" fill="#155a5e">'+fmt(left)+'</text>'+
              '<text x="170" y="149" fill="#953c12">R · east</text><text x="'+(p+14)+'" y="125" fill="#953c12">'+fmt(right)+'</text></g>';
            get("delay").textContent="Choice L leaves "+fmt(left-first)+" moves between the reads. Choice R leaves "+fmt(right-first)+". After the first choice, the next new index is "+(6*n-2)+".";
        }
        get("size").addEventListener("input",clocks);
        clocks();
        for(const b of get("samples").children)b.addEventListener("click",()=>{
            const t=b.dataset.trial;
            if(t!=="base")choose(+t);
            select.selectedIndex=t==="base"?0:1;
            showWord();
            history.replaceState(null,"","#pick-"+index);
        });
    }
    function clock892(reset){
        const n=+get("size").value,btn=[...get("switch").children];
        const all=JSON.parse(get("clock-data").textContent);
        if(reset)btn.forEach((b,j)=>b.textContent=group.cases[0].rule[69+j]);
        const bits=btn.map(b=>b.textContent).join("");
        btn.forEach((b,j)=>b.setAttribute("aria-label","Choice "+(j+1)+" is "+b.textContent+". Toggle letter"));
        get("value").value=n;
        const lines=[0,1,2,3,4].map(i=>all.find(q=>q.bits===bits.slice(0,i)));
        const ts=lines.map(q=>q.slope*n-q.subtract),last=lines[4];
        const text=(x,y,label,end=false)=>'<text x="'+x+'" y="'+y+'" text-anchor="'+(end?'end':'start')+'">'+label+'</text>';
        get("fork").innerHTML='<title>Moves to five free reads after '+bits+' at reference '+n+'</title><g font-size="16" font-family="system-ui,sans-serif" fill="#163739">'+text(5,19,"Prior")+text(78,19,"Moves")+text(418,19,"Gap",true)+ts.map((t,j)=>{
           const y=53+44*j,fill=j===4?"#ad4616":"#156865",w=221*t/ts[4];
           return text(5,y,lines[j].bits||"Start")+text(337,y,fmt(t),true)+text(418,y,j?"+"+fmt(t-ts[j-1]):"—",true)+'<rect x="70" y="'+(y+7)+'" width="'+w+'" height="7" rx="3" fill="'+fill+'"/>';
        }).join("")+'</g>';
        get("delay").textContent="After "+bits+", the fifth free read is at rank "+(6*n+1)+" on move "+fmt(ts[4])+" at ("+last.x+", "+last.y+") facing "+last.heading+". "+data.filter(x=>x.cases[0].rule.slice(69,73)===bits).length+" of the 396 selected rules at reference twelve start with these choices.";
        get("left").textContent="On the all-left branch, the "+fmt(n)+"th free read occurs at "+fmt(540*n-303+4*(n-3))+" moves. After the second choice, each additional left turn adds one square circuit through this read.";
        get("clock-proof").href=root+"Read"+bits+".lean";
    }
    if(ref===12){
        get("size").addEventListener("input",()=>clock892(false));
        get("reset").addEventListener("click",()=>{get("size").value=12;clock892(true);});
        for(const b of get("switch").children)b.addEventListener("click",()=>{b.textContent=b.textContent==="R"?"L":"R";clock892(false);});
    }

    if(ref===17) {
        const el=id=>document.getElementById(id);
        const opts=JSON.parse(el("options19").textContent);
        const picker=get("branch"),pad=get("padding");
        function render(){
            const {key,kept,tail,order,path,dx,dy,cut,removed}=opts[picker.selectedIndex];
            const bold=document.createElement("strong");
            bold.textContent=tail.slice(kept);
            get("suffix").replaceChildren(tail.slice(0,kept),bold);
            const img=get("preview");
            get("poster").href=img.src=root+"Nineteen"+key+"/plate.png";
            img.alt="Period 1,452, order "+order+" with displacement ("+dx+", "+dy+")";
            get("joint").href=root+(cut?"Cut19":"Eight")+key+".lean";
            pad.disabled=cut;
            if(cut)pad.value=0;
            const links=get("family");links.replaceChildren();
            if(!pad.value||!pad.checkValidity()){
                get("explain").textContent="Choose a whole number from 0 to 1,000.";
                return;
            }
            get("explain").textContent="Order "+fmt(+order)+" moves by ("+dx+", "+dy+") per period. The path starts repeating at "+fmt(path)+" moves. "+
                (cut?"Cyclic reading supplies "+removed+" final left turn"+(removed===1?".":"s."):"The suffix has "+tail.length+" letters before padding.");
            for(let n=12;n<=19;n++){
                const w=("L".repeat(n-2)+"RL").repeat(6).slice(0,-3)+tail+"R".repeat(+pad.value);
                const a=document.createElement("a");
                a.href="data:text/plain;charset=utf-8,"+encodeURIComponent(w+"\n");
                a.download="period-"+(80*n-68)+"-"+key+"-"+w.length+".txt";
                a.textContent="Period "+fmt(80*n-68)+" · "+fmt(w.length)+" letters";
                links.append(a);
            }
        }
        picker.addEventListener("change",render);pad.addEventListener("input",render);render();
        const {groups,stem}=JSON.parse(el("swaps19").textContent);
        const box=el("switches"),choice=el("class19"),pick=el("edge19"),clock=el("clock19");
        const graph=el("graph19"),cards=el("routes19");
        const teal="#12665d",orange="#b74613",ink="#163536";
        let block,places,run,current;
        const node=(kind,attributes={},text="")=>{
            const v=document.createElementNS("http://www.w3.org/2000/svg",kind);
            for(const [k,s] of Object.entries(attributes))v.setAttribute(k,s);
            if(text)v.textContent=text;
            return v;
        };
        const narrowGraph=window.matchMedia("(max-width: 840px)");
        function selectGroup(keep=false){
            block=groups[choice.selectedIndex];
            const tiers=new Map();
            for(const [id,{bits}]of Object.entries(block.members)){
                let inversions=0;
                for(let i=0;i<6;i++)if(bits[i]==="1")inversions+=bits.slice(i+1).split("0").length-1;
                if(!tiers.has(inversions))tiers.set(inversions,[]);
                tiers.get(inversions).push(id);
            }
            const vertical=narrowGraph.matches;
            graph.setAttribute("viewBox",vertical?"0 0 292 624":"0 0 960 220");
            places={};
            for(const [level,ids] of tiers){
                ids.sort((a,b)=>block.members[a].bits.localeCompare(block.members[b].bits));
                ids.forEach((id,k)=>{
                    const f=level/(tiers.size-1),r=k-(ids.length-1)/2;
                    places[id]=vertical?[146+96*r,30+564*f]:[48+864*f,110+76*r];
                });
            }
            el("group19").textContent=Object.keys(places).length+" endings with "+block.weight+" ones and final bit "+block.last+" meet at "+fmt(block.clock)+" moves. Choose any of the "+block.edges.length+" exchanges.";
            if(keep===true){chart();return}
            pick.replaceChildren();
            block.edges.forEach(([a,b],i)=>{
                const op=document.createElement("option");
                op.textContent=block.members[a].ending+" ↔ "+block.members[b].ending;
                op.value=i;pick.append(op);
            });
            showPair();
        }
        function chart(){
            graph.replaceChildren();
            for(const [i,[a,b]] of block.edges.entries()){
                const [x1,y1]=places[a],[x2,y2]=places[b],on=i===pick.selectedIndex;
                const line=node("line",{x1,y1,x2,y2,stroke:on?ink:"#9bb4b1","stroke-width":on?6:2});
                line.style.cursor="pointer";
                line.addEventListener("click",()=>{pick.selectedIndex=i;showPair()});
                graph.append(line);
            }
            for(const [id,[x,y]]of Object.entries(places)){
                const {bits,ending}=block.members[id];
                const active=current.slice(0,2).indexOf(id);
                const g=node("g",{transform:"translate("+x+" "+y+")",tabindex:0,role:"button","aria-label":"Inspect "+ending+", parity "+bits,"aria-pressed":active>=0});
                const fill=active<0?"#fffdf5":active?orange:teal;
                g.append(node("rect",{x:-41,y:-24,width:82,height:48,rx:5,stroke:active<0?"#67918a":fill,fill}));
                g.append(node("text",{"text-anchor":"middle",y:-4,fill:active<0?ink:"white","font-size":16,"font-weight":600},bits));
                g.append(node("text",{"text-anchor":"middle",y:14,fill:active<0?ink:"white","font-size":13},ending));
                const activate=()=>{
                    const edges=block.edges.map(([a,b],i)=>id===a||id===b?i:-1).filter(i=>i>=0);
                    pick.selectedIndex=edges[(edges.indexOf(pick.selectedIndex)+1)%edges.length];
                    showPair();
                };
                g.addEventListener("click",activate);
                g.addEventListener("keydown",e=>{if(e.key===" "||e.key==="Enter"){e.preventDefault();activate();graph.querySelector('[aria-label^="Inspect '+ending+'"]').focus()}});
                graph.append(g);
            }
        }
        function replay(word,start,len){
            const tape=new Map(),states=[];
            let x=0,y=0,h=0;
            for(let t=0;t<=start+len;t++){
                const key=x+4096*y,z=tape.get(key)||0;
                if(t>=start)states.push([x,y,h,z]);
                tape.set(key,z+1);
                h=(h+(word[z%word.length]==="R"?1:3))%4;
                x+=dx[h];y+=dy[h];
            }
            return states;
        }
        function showPair(){
            current=block.edges[pick.selectedIndex];chart();
            const [a,b,start,len1,len2,rank,x,y,shared]=current,total=len1+len2+1;
            clock.max=total;clock.value=Math.max(1,Math.min(len1,len2));
            el("comparison19").textContent="At move "+fmt(start)+" the rules diverge at ("+x+", "+y+"). The two walks take "+len1+" and "+len2+" moves. "+(shared?"They share "+shared+" interior cell"+(shared>1?"s.":"."):"Their interiors are disjoint.");
            cards.replaceChildren();
            run=[a,b].map((id,k)=>{
                const {ending,module}=block.members[id];
                const word=stem+ending, states=replay(word,start,total);
                const article=document.createElement("div"),title=document.createElement("code");
                const other=block.members[k?a:b].ending;
                for(const [i,c]of [...ending].entries()){
                    const e=document.createElement(c===other[i]?"span":"strong");e.textContent=c;title.append(e);
                }
                const svg=node("svg",{viewBox:"0 0 380 284",role:"img","aria-label":"Excursions of "+ending});
                const status=document.createElement("p"),links=document.createElement("div");
                links.className="six-links";
                const file=document.createElement("a");
                file.href="data:text/plain;charset=utf-8,"+encodeURIComponent(word+"\n");file.download="ending-"+ending+".txt";file.textContent="Download rule";
                const proof=document.createElement("a");proof.href=root+module+".lean";proof.textContent="Lean proof";
                links.append(file," · ",proof);
                article.append(title,svg,status,links);cards.append(article);
                return {states,svg,status,split:k?len2:len1};
            });
            showStep();
        }
        function showStep(){
            const t=+clock.value,n=+clock.max;
            el("elapsed19").textContent="Move "+fmt(current[2]+t)+" · "+(t===n?"Reunited":fmt(t)+" of "+fmt(n)+" steps");
            run.forEach(({states,svg,status,split},k)=>{
                const xs=states.map(q=>q[0]),ys=states.map(q=>q[1]);
                const l=Math.min(...xs),r=Math.max(...xs),b=Math.min(...ys),u=Math.max(...ys);
                const s=Math.min(54,332/(r-l||1),236/(u-b||1));
                const pt=([x,y])=>[190+(x-(l+r)/2)*s,142-(y-(b+u)/2)*s];
                const draw=(a,z,col,w)=>{
                    if(z>a)svg.append(node("polyline",{points:states.slice(a,z+1).map(pt).join(" "),fill:"none",stroke:col,"stroke-width":w,"stroke-linecap":"round","stroke-linejoin":"round"}));
                };
                svg.replaceChildren();
                draw(0,n,"#d7ded7",3);
                draw(0,Math.min(t,split),k?orange:teal,5);
                draw(split,Math.min(t,n-1),k?teal:orange,5);
                draw(n-1,t,ink,5);
                const [cx,cy]=pt(states[0]),[px,py]=pt(states[t]);
                svg.append(node("circle",{cx,cy,r:5,fill:ink}));
                const [x,y,h,z]=states[t];
                svg.append(node("path",{d:"M0 -10 L8 8 L0 5 L-8 8 Z",fill:ink,stroke:"white","stroke-width":1.5,transform:"translate("+px+" "+py+") rotate("+90*h+")"}));
                status.textContent="("+x+", "+y+") facing "+compass[h]+" · "+z+" earlier departures";
            });
        }
        box.hidden=false;
        choice.addEventListener("change",selectGroup);pick.addEventListener("change",showPair);
        clock.addEventListener("input",showStep);
        for(const [id,increment] of [["begin",-Infinity],["back",-1],["add",1],["finish",Infinity]]){
            el(id+"19").addEventListener("click",()=>{clock.value=Math.max(0,Math.min(+clock.max,+clock.value+increment));showStep()});
        }
        narrowGraph.addEventListener("change",()=>selectGroup(true));
        selectGroup();
    }
    if(ref===16){
        const options=JSON.parse(document.getElementById("options18").textContent);
        const picker=get("branch"),pad=get("padding"),links=get("family");
        function render(){
            const {key,kept,tail,order,path,dx,dy,cut}=options[picker.selectedIndex];
            const extra=document.createElement("strong");
            extra.textContent=tail.slice(kept);
            get("suffix").replaceChildren(tail.slice(0,kept),extra);
            const id=cut?"Cx1":key;
            const img=get("preview");
            get("poster").href=img.src=root+"Next"+id+"/plate.png";
            img.alt="Period 1,372, order "+order+" with displacement ("+dx+", "+dy+")";
            get("joint").href=root+(cut?"WrittenCx1":"Seven"+key)+".lean";
            pad.disabled=cut;
            if(cut)pad.value=0;
            links.replaceChildren();
            if(!pad.value||!pad.checkValidity()){
                get("explain").textContent="Choose a whole number from 0 to 1,000.";
                return;
            }
            get("explain").textContent="Order "+order+" moves by ("+dx+", "+dy+") per period. The path starts repeating at "+fmt(path)+" moves. "+
                (cut?"The first four left turns supply the last four reads when the rule wraps.":"The shared suffix has "+tail.length+" letters before padding.");
            for(let n=12;n<=18;n++){
                const word=("L".repeat(n-2)+"RL").repeat(6).slice(0,-3)+tail+"R".repeat(+pad.value);
                const a=document.createElement("a");
                a.href="data:text/plain;charset=utf-8,"+encodeURIComponent(word+"\n");
                a.download="period-"+(80*n-68)+"-"+key+"-"+word.length+".txt";
                a.textContent="Period "+fmt(80*n-68)+" · "+fmt(word.length)+" letters";
                links.append(a);
            }
        }
        picker.addEventListener("change",render);
        pad.addEventListener("input",render);
        render();
    }
    if(ref===15){
        const options=JSON.parse(document.getElementById("choices17").textContent);
        const picker=get("branch"),pad=get("padding"),links=get("family");
        const render=()=>{
            const {key,kept,tail,order,path,dx,dy}=options[picker.selectedIndex];
            const added=document.createElement("strong");
            added.textContent=tail.slice(kept);
            get("suffix").replaceChildren(tail.slice(0,kept),added);
            const img=get("preview");
            get("poster").href=img.src=root+"Extend"+key+"/plate.png";
            img.alt="Branch "+key+", unpadded rule, period 1,292, order "+order;
            get("joint").href=root+"Six"+key+".lean";
            links.replaceChildren();
            if(!pad.value||!pad.checkValidity()){
                get("explain").textContent="Choose a whole number from 0 to 1,000.";
                return;
            }
            get("explain").textContent="The suffix has "+tail.length+" letters before padding. At seventeen, order "+order+" travels by ("+dx+", "+dy+") every 1,292 moves. The unpadded path starts repeating at move "+fmt(path)+".";
            for(let n=12;n<=17;n++){
                const word=("L".repeat(n-2)+"RL").repeat(6).slice(0,-3)+tail+"R".repeat(+pad.value);
                const a=document.createElement("a");
                a.href="data:text/plain;charset=utf-8,"+encodeURIComponent(word+"\n");
                a.download="period-"+(80*n-68)+"-shared-"+key+"-"+word.length+".txt";
                a.textContent="Period "+fmt(80*n-68)+" · "+fmt(word.length)+" letters";
                links.append(a);
            }
        };
        picker.addEventListener("change",render);
        pad.addEventListener("input",render);
        render();
        const logs=JSON.parse(document.getElementById("moves17").textContent);
        const slider=document.getElementById("instant17");
        const drawSwap=()=>{
            const t=+slider.value;
            const xy=(point)=>[(point[0]+12)*10,(13-point[1])*10];
            document.getElementById("clock17").textContent="After "+fmt(276085+t)+" moves";
            for(const [j,steps] of logs.entries()){
                const [x,y,h,r,u]=steps[t];
                const [X,Y]=xy(steps[t]);
                const first=j===0?8:648;
                const path=(start,end,ink,weight)=>end>start?'<polyline points="'+steps.slice(start,end+1).map(q=>xy(q).join(",")).join(" ")+'" stroke="'+ink+'" stroke-width="'+weight+'" fill="none" stroke-linejoin="round"/>':"";
                const svg=document.getElementById("view17-"+j);
                const desc="("+x+", "+y+") · facing "+compass[h]+" · read "+r+" · turn "+u;
                svg.innerHTML='<title>'+desc+'</title>'+path(0,657,"#cddbd8",1.7)+
                    path(0,Math.min(first,t),j?"#116764":"#b6521e",2.2)+
                    path(first,Math.min(t,656),j?"#b6521e":"#116764",2.2)+
                    path(656,t,"#1d3940",2.5)+'<circle cx="150" cy="210" r="3.4" fill="#b6521e"/>'+
                    '<g transform="translate('+X+' '+Y+') rotate('+(90*h)+')"><circle r="6" fill="white" stroke="#102936"/><path d="M0 -5 L3 4 L0 2 L-3 4Z" fill="#102936"/></g>';
                svg.setAttribute("aria-label",desc);
                document.getElementById("here17-"+j).textContent=desc;
            }
        };
        slider.oninput=drawSwap;
        for(const b of document.querySelectorAll("[data-meet]"))b.onclick=()=>{slider.value=b.dataset.meet;drawSwap();};
        drawSwap();
        const el=id=>document.getElementById(id+"17");
        const trees=JSON.parse(el("trees").textContent);
        let word="";
        function branch(value){
            word=value;
            const [depth,ends,win,stop]=trees[el("parent").value];
            const n=2**(depth-word.length);
            let yes=0,no=0,p=0;
            for(const [prefix,k] of ends){
                if(word.startsWith(prefix))p=k;
                const count=word.startsWith(prefix)?n:prefix.startsWith(word)?2**(depth-prefix.length):0;
                if(k===1292)yes+=count;
                else no+=count;
            }
            el("bits").textContent=(word||"No new letters yet")+" · "+word.length+"/"+depth;
            el("outcomes").innerHTML=[["Ways to finish",n],["Period 1,292",yes],["Other highways",no],["Need more choices",n-yes-no]].map(([key,x])=>"<div>"+key+"<b>"+fmt(x)+"</b></div>").join("");
            el("decision").textContent=p?"Period "+fmt(p)+" is fixed. Later choices cannot change this highway.":word.length===depth?"The walker needs another letter. The search leaves longer continuations open.":"Add L or R to narrow the search.";
            el("left").disabled=el("right").disabled=!!p||word.length===depth;
            el("undo").disabled=!word;
            el("win").disabled=!win;
            el("stop").disabled=!stop;
        }
        el("parent").onchange=()=>branch("");
        el("win").onclick=()=>branch(trees[el("parent").value][2]);
        el("stop").onclick=()=>branch(trees[el("parent").value][3]);
        el("left").onclick=()=>branch(word+"L");
        el("right").onclick=()=>branch(word+"R");
        el("undo").onclick=()=>branch(word.slice(0,-1));
        el("clear").onclick=()=>branch("");
        branch("");
    }
    if(ref===14){
        const el=id=>document.getElementById(id+"16");
        const [options,trees]=JSON.parse(el("extensions").textContent);
        const pad=get("padding"),choice=get("branch"),links=get("family");
        function make(){
            const item=options[+choice.value];
            const {old,tail,t,path,full,mod,proof,order,shift,wrap}=item;
            get("suffix").replaceChildren(tail.slice(0,old));
            const addition=document.createElement("strong");
            addition.textContent=tail.slice(old);
            get("suffix").appendChild(addition);
            el("explain").textContent="All five rules end in the same "+tail.length+" letters before padding. At sixteen the path starts repeating at move "+fmt(path)+", full readings at "+fmt(full)+" and the proof begins at "+fmt(t)+". The shift is ("+shift.join(", ")+"). "+
                (wrap?"This version uses seven left turns from the beginning of the rule. Leave the padding at zero.":"Add any number of right turns to all five words.");
            pad.disabled=wrap;
            if(wrap)pad.value=0;
            el("prior").textContent=old===180?"489":"476";
            el("prior").href="data/family-24/period-972/"+(old===180?"Branch1":"Shared15x265")+"/plate.png";
            document.getElementById("time15").textContent=old===180?"217,575":"231,227";
            el("plate").textContent=order;
            el("plate").href=root+mod+"/plate.png";
            el("time").textContent=fmt(t);
            get("joint").href=root+proof+".lean";
            links.replaceChildren();
            if(!pad.value||!pad.checkValidity())return;
            for(let n=12;n<=16;n++){
                const word=("L".repeat(n-2)+"RL").repeat(6).slice(0,-3)+tail+"R".repeat(+pad.value);
                const a=document.createElement("a");
                a.href="data:text/plain;charset=utf-8,"+encodeURIComponent(word+"\n");
                a.download="period-"+(80*n-68)+"-shared-"+old+"-"+word.length+".txt";
                a.textContent="Period "+fmt(80*n-68)+" · "+fmt(word.length)+" letters";
                links.appendChild(a);
            }
        }
        pad.addEventListener("input",make);
        choice.addEventListener("change",make);
        make();
        let word="";
        function branch(value){
            word=value;
            const [depth,ends,win,stop]=trees[el("parent").value];
            const n=2**(depth-word.length);
            let yes=0,no=0,p=0;
            for(const [prefix,k] of ends){
                if(word.startsWith(prefix))p=k;
                const count=word.startsWith(prefix)?n:prefix.startsWith(word)?2**(depth-prefix.length):0;
                if(k===1212)yes+=count;
                else no+=count;
            }
            el("bits").textContent=(word||"No new letters yet")+" · "+word.length+"/"+depth;
            el("outcomes").innerHTML=[["Ways to finish",n],["Period 1,212",yes],["Other highways",no],["Need more choices",n-yes-no]].map(([key,x])=>"<div>"+key+"<b>"+fmt(x)+"</b></div>").join("");
            el("decision").textContent=p?"Period "+fmt(p)+" is fixed. No later choice is read.":word.length===depth?"The walker needs another letter. The search leaves longer continuations open.":"Add L or R to narrow the search.";
            el("left").disabled=el("right").disabled=!!p||word.length===depth;
            el("undo").disabled=!word;
            el("win").disabled=!win;
            el("stop").disabled=!stop;
        }
        el("parent").onchange=()=>branch("");
        el("win").onclick=()=>branch(trees[el("parent").value][2]);
        el("stop").onclick=()=>branch(trees[el("parent").value][3]);
        el("left").onclick=()=>branch(word+"L");
        el("right").onclick=()=>branch(word+"R");
        el("undo").onclick=()=>branch(word.slice(0,-1));
        el("clear").onclick=()=>branch("");
        branch("");
    }
    if(ref===12||ref===13){
        const links=get("family"),pad=get("padding");
        function makeFamily(){
            links.replaceChildren();
            if(!pad.value||!pad.checkValidity())return;
            for(const n of (ref===13?[12,13,14,15]:[12,13,14])){
                const w=("L".repeat(n-2)+"RL").repeat(6).slice(0,-3)+get("suffix").textContent+"R".repeat(+pad.value);
                const a=document.createElement("a");
                a.href="data:text/plain;charset=utf-8,"+encodeURIComponent(w+"\n");
                a.download="period-"+(80*n-68)+"-"+w.length+".txt";
                a.textContent="Period "+fmt(80*n-68)+" · "+fmt(w.length)+" letters";
                links.appendChild(a);
            }
        }
        if(ref===13){
            const branch=get("branch"),path="data/family-24/period-972/";
            get("choose").hidden=false;
            function choose(){
                const item=branch.selectedOptions[0].dataset;
                get("suffix").querySelector("strong").textContent=branch.value;
                get("last").textContent=item.index;
                get("last").href=path+item.module+"/plate.png";
                get("clock").textContent=item.step;
                get("used").textContent=152+branch.value.length;
                get("joint").href=path+item.proof+".lean";
                makeFamily();
            }
            branch.addEventListener("change",choose);
            choose();
        }
        pad.addEventListener("input",makeFamily);
        makeFamily();
    }
    if(ref===13){
        const el=id=>document.getElementById(id+"15");
        const [win,stop,ends]=JSON.parse(el("forks").textContent);
        let path="";
        function branch(value){
            path=value;
            const n=2**(28-path.length);
            const found=ends.find(([w])=>path.startsWith(w));
            let yes=0,no=0;
            for (const [word,p] of ends){
                let count=path.startsWith(word)?n:word.startsWith(path)?2**(28-word.length):0;
                if(p==="1132")yes+=count;
                else no+=count;
            }
            el("bits").textContent=(path||"No new letters yet")+" · "+path.length+"/28";
            el("outcomes").innerHTML=[["Ways to finish",n],["Period 1,132",yes],["Other highways",no],["Need more choices",n-yes-no]].map(([k,x])=>"<div>"+k+"<b>"+fmt(x)+"</b></div>").join("");
            el("decision").textContent=found?"Period "+fmt(+found[1])+" is fixed. The full sequence of reads repeats up to translation from move "+fmt(+found[2])+". Further choices are never read.":path.length===28?"This approach asks for another letter. A longer continuation might work.":"Choose another turn to narrow the search.";
            el("left").disabled=el("right").disabled=!!found||path.length===28;
            el("back").disabled=!path;
        }
        for(const [id,value]of [["win",win],["stop",stop],["clear",""]])el(id).onclick=()=>branch(value);
        el("back").onclick=()=>branch(path.slice(0,-1));
        el("left").onclick=()=>branch(path+"L");
        el("right").onclick=()=>branch(path+"R");
        branch("");
        el("choices").hidden=false;
    }
    choose(ref===17?14:ref===16?251:ref===15?610:ref===14?160:ref===13?11:ref===12?265:ref===11?206:ref===10?176:ref===9?84:66);
    get("lab").hidden=false;
    fromURL();
})();
