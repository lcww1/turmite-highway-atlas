(() => {
    const by = s => document.getElementById(s);
    const inputs = ["n","a","b","c"].map(k=>by("ref-"+k));
    const choose = by("known-orders"), size = by("make-size"), grid = by("make-grid");
    const src = JSON.parse(by("make-data").textContent);
    const fmt = k => Number(k).toLocaleString("en-GB");
    const flip = (n,[a,b,c]) => [n-5-a,n-4-b,n-2-c];
    const key = (n,d) => [n,...[d,flip(n,d)].sort((p,q)=>p[0]-q[0]||p[1]-q[1]||p[2]-q[2])[0]].join("-");
    const records = new Map();
    let current, url;
    for (const row of src) {
        const label = key(+row.n,[+row.a,+row.b,+row.c]);
        if (!records.has(label)||+row.B<+records.get(label).B) records.set(label,row);
    }
    choose.add(new Option("Custom split",""));
    for (const label of [...records.keys()].sort((a,b)=>a.localeCompare(b,"en",{numeric:true}))) {
        const [n,...d] = label.split("-").map(Number);
        choose.add(new Option("n = "+n+"   ·   ("+d.join(", ")+")   /   ("+flip(n,d).join(", ")+")",label));
    }
    function lift(n,d) {
        const count=new Map(), directions=[[0,1],[1,0],[0,-1],[-1,0]];
        const low=[3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5];
        let x=0,y=0,h=1;
        function step(r,q=1) {
            const k=y-x;
            for (let i=x-2;i>=low[k+6];i-=2) {
                const label=i+","+(i+k);
                count.set(label,(count.get(label)||0)+q);
            }
            h=(h+r+4)%4;
            x+=directions[h][0];y+=directions[h][1];
        }
        const m=n-2;
        for (const [a,b,c] of [d,flip(n,d)]) {
            const gaps=[0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(a+2),4*a+2,2,8,4*(b+1),4*b,
                4*(m-1),1,8,2,1,4*m,4*c,4*c,1,4*(m-1)+2,4*(m-1),0,1,4*m];
            for (const g of gaps) {
                step(1);
                if (g>=4) for (let j=0;j<4;j++) step(-1,Math.floor(g/4));
                for (let j=0;j<g%4;j++) step(-1);
            }
        }
        const max=Math.max(...count.values());
        let svg='<title>Prior departures for length '+n+', split '+d.join(", ")+'</title>';
        for(let x=-5;x<=4;x++) for(let y=3;y>=-5;y--) {
            const X=6+(x+5)*36,Y=6+(3-y)*36;
            const v=count.get(x+","+y)||0;
            const zone=x>=low[y-x+6];
            if (!zone) continue;
            const head=x===0&&y===0, strong=v/max>.54;
            const fill=head?"#af421d":v?(strong?"#1c6060":"#b7d9cf"):"#fffdf8";
            const ink=(head||strong)?"#fff":"#112f32";
            svg+='<g data-cell="'+x+','+y+'"><title>('+x+', '+y+') · '+fmt(v)+' departures</title><rect x="'+X+'" y="'+Y+'" width="34" height="34" fill="'+fill+'" stroke="#bbccc4"/>';
            if (v) svg+='<text x="'+(X+17)+'" y="'+(Y+21)+'" text-anchor="middle" fill="'+ink+'" font-size="'+Math.min(14,48/String(v).length)+'">'+v+'</text>';
            svg+='</g>';
        }
        grid.innerHTML=svg;
        grid.setAttribute("aria-label","Required earlier departures. "+count.size+" occupied sites, peak "+fmt(max)+". Head at the origin, facing east.");
    }
    function download() {
        if (url) {URL.revokeObjectURL(url);url=null;}
        by("make-word").value="";
        by("make-save").hidden=true;
        if (!current) return;
        const length=size.valueAsNumber, B=+current.B;
        const old=length===55 && !!current.fixed;
        const direct=current.direct && length===current.direct[0].length;
        const fixed=old||direct;
        if (!fixed && (!size.checkValidity()||!Number.isInteger(length)||length<+current.threshold)) {
            const choices=current.direct ? current.direct[0].length+(current.fixed?", 55":"")+" or " : "";
            by("make-reason").textContent="Choose "+choices+"a whole number from "+fmt(current.threshold)+" to 1,000,000.";
            return;
        }
        let s=direct?current.direct[0]:old?current.fixed:current.rule.repeat(Math.ceil(B/current.rule.length)).slice(0,B)+"L".repeat(length-B);
        const change=(s+s).indexOf(s,1)<length;
        if (change) s=s.slice(0,-1)+"R";
        by("make-word").value=s;
        const extra=length-B;
        const link=by("make-proof"), n=+current.n;
        const root="data/family-24/";
        if (fixed) {
            const dir=root+(old?"period-412/":"period-492/");
            link.href=dir+(old?current.proof55:"Small"+length+"x"+current.direct[1])+".lean";
            link.nextElementSibling.href=dir+(old?"fixed":"fixed"+n)+".csv";
            link.textContent="Lean proof for this word";
        } else if (n===6||n===7) {
            const dir=root+"period-"+(80*n-68)+"/";
            link.href=dir+"Bound"+current.order.padStart(2,"0")+".lean";
            link.nextElementSibling.href=dir+"bounds.csv";
            link.textContent="Lean proof for every length from "+fmt(current.threshold);
        } else {
            link.href=root+"realisation/"+(n===5?"Order5x"+current.B+".lean":"Completion.lean");
            link.nextElementSibling.href=root+"realisation/prefixes.csv";
            link.textContent=n===5?"Lean proof for every length from "+fmt(current.threshold):"General theorem for measured bounds";
        }
        by("make-reason").textContent=fixed?"Direct "+length+"-letter witness for period "+(80*n-68)+".":"Keep "+fmt(B)+" cyclic letters"+(extra?
            " and add "+fmt(extra)+" more"+(change?" with a final R to avoid repetition.":", all L.") :
            ". This prefix is already primitive.");
        url=URL.createObjectURL(new Blob([s+"\n"],{type:"text/plain"}));
        const a=by("make-save");
        a.href=url;
        a.download="turmite-"+current.n+"-"+[current.a,current.b,current.c].join("-")+"-"+length+".txt";
        a.hidden=false;
    }
    function update() {
        const [n,...d]=inputs.map(x=>x.valueAsNumber);
        const note=by("make-note");
        current=null;
        download();
        by("make-detail").hidden=true;
        choose.value="";
        if (!Number.isInteger(n)||n<5||n>1000000) {
            note.textContent="Choose a whole reference length from 5 to 1,000,000.";
            return;
        }
        const max=[n-5,n-4,n-2];
        d.forEach((x,i)=>inputs[i+1].max=max[i]);
        if (d.some((x,i)=>!Number.isInteger(x)||x<0||x>max[i])) {
            note.textContent="Choose whole counts from zero through "+max.join(", ")+", respectively.";
            return;
        }
        const label=key(n,d);
        current=records.get(label);
        choose.value=current?label:"";
        const first=28*(n-2)+8*(d[0]+d[1]+d[2])+66;
        by("make-period").textContent="Least period "+fmt(80*n-68);
        by("make-pair").textContent="("+d.join(", ")+") and ("+flip(n,d).join(", ")+") give "+fmt(first)+" + "+fmt(80*n-68-first)+" moves.";
        by("make-branch").textContent="Required prefix "+fmt(6*n-3)+" letters. First free read at move "+fmt(n===5?1034:n===6?2112:268*n-231)+".";
        lift(n,d);
        by("make-detail").hidden=false;
        by("make-download").hidden=!current;
        if (current) {
            note.textContent="A blank start is known. The two block phases describe the same order.";
            by("make-source").textContent="The "+fmt(current.rule.length)+"-letter source reaches ("+[current.a,current.b,current.c].join(", ")+") at "+fmt(current.time)+" moves. The guarantee starts at length "+fmt(current.threshold)+".";
            if (current.direct) {
                by("make-source").textContent+=" Also available at "+current.direct[0].length+(current.fixed?" and 55":"")+" letters.";
            }
            size.min=current.direct?current.direct[0].length:current.threshold;
            size.value=current.threshold;
            download();
        } else {
            note.textContent="This split has a finite seed. The table has no blank-start witness for it.";
        }
    }
    function load(label) {
        label.split("-").forEach((x,i)=>inputs[i].value=x);
        update();
    }
    choose.addEventListener("change",()=>{if(choose.value)load(choose.value);else inputs[0].focus();});
    inputs.forEach(x=>x.addEventListener("input",update));
    size.addEventListener("input",download);
    function locate() {
        const m=/^#target-(\d+-\d+-\d+-\d+)$/.exec(location.hash);
        if (m) {load(m[1]);by("make-order").scrollIntoView();}
    }
    document.querySelectorAll("[data-choice]").forEach(a=>a.onclick=event=>{
        if(event.metaKey||event.ctrlKey||event.shiftKey||event.altKey)return;
        event.preventDefault();location.hash="target-"+a.dataset.choice;load(a.dataset.choice);by("make-order").scrollIntoView();
    });
    by("make-order").hidden=false;
    update();
    locate();
    window.addEventListener("hashchange",locate);
})();
