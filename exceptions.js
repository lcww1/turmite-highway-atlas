"use strict";
(() => {
    const get = id => document.getElementById(id);
    const input = get("length-input"), turn = get("turn-index");
    const rows = JSON.parse(get("classification-data").textContent);
    const format = v => v.toLocaleString("en-GB");
    const buttons = [...document.querySelectorAll("button[data-length]")];
    const svg = (name, attributes) => {
        const node = document.createElementNS("http://www.w3.org/2000/svg", name);
        for (const [k,v] of Object.entries(attributes)) node.setAttribute(k,v);
        return node;
    };
    function gaps(n, [a,b,c], exceptional) {
        const m = n-2n, u = 4n*(m-1n);
        if (exceptional) return [0n,0n,1n,2n,8n,4n,u,u,2n,4n*(a+2n),4n*a+2n,2n,8n,4n*(b+1n),
            4n*b,u,1n,8n,2n,1n,4n*m,4n*c,4n*c,1n,u+2n,u,0n,1n,4n*m];
        return [0n,5n,1n,1n,4n*m,4n*a,4n*a,1n,2n,8n,4n,u,u,2n,4n*m+1n,6n,0n,4n*(b+1n),4n*b,4n*c+6n,4n*c];
    }
    const sum = values => values.reduce((total,v) => total+v,0n);
    function show() {
        const text = input.value.trim();
        const n = /^[0-9]+$/.test(text) ? BigInt(text) : 0n;
        for (const b of buttons) b.setAttribute("aria-pressed",n===BigInt(b.dataset.length));
        get("split-view").hidden = n<7n;
        if (n<7n) {
            get("period-result").textContent = "Enter a whole number from 7 upwards.";
            get("proof-result").textContent = "";
            return;
        }
        let verified=true, step=47448890655n+68768320n*(n-690n), dx=-2,dy=-2;
        let period=56n*n-52n, first=[2n,0n,n-6n], second=[n-4n,n-4n,0n];
        let lengths;
        if (n<690n) {
            const [formal,p,t,x,y,a,b,l,r] = rows[Number(n)-7];
            verified=formal; period=BigInt(p); step=BigInt(t); dx=x; dy=y;
            first=a.map(BigInt); second=b.map(BigInt); lengths=[BigInt(l),BigInt(r)];
        }
        const special = [65n,143n,283n].includes(n);
        const pair = [first,second].map(counts => gaps(n,counts,special));
        const moves = pair.map(g => sum(g)+BigInt(g.length));
        const squares = sum(pair.flat().map(v => v/4n));
        if (sum(moves)!==period || (lengths && lengths.some((v,i) => v!==moves[i]))) {
            throw new Error("Block totals disagree with the classification table");
        }
        get("period-result").textContent = "Length "+format(n)+" · "+format(period)+" moves · "+
            (special ? "80n − 68" : "56n − 52");
        get("proof-result").textContent = n>=690n ? "Lean proves the formula for every length from 690 onward."
            : n===9n ? "Lean proves this period and all three first onsets. The path starts translating at 756,289,068, the pose at 756,289,069 and the full read at 756,289,256."
            : [61n,38n,55n,48n,42n].includes(n) ? "Lean proves this least period from blank in the five-case extension. The entrance can be later than the first translating position."
            : n===39n && verified ? "Lean proves least period 2,132 from blank. The proof uses a sufficient entrance at move 6,222,103,544."
            : verified ? "This blank-start period has a Lean proof in the published developments."
            : "The computational survey gives this period. This length is among the 558 still awaiting a formal proof.";
        get("entrance-result").textContent = "Sufficient entrance at move "+format(step)+
            " · drift ("+dx+", "+dy+") · "+(special?24:20)+" edges per spatial repeat.";
        const link=get("entry-plate");
        link.hidden = !special && n>28n && n!==236n;
        if (!link.hidden) link.href = special ? "#n"+n : n<=16n
            ? "index.html#"+"L".repeat(Number(n)-2)+"RL" : "single-right.html#"+(n===236n?"split-test":"n"+n);
        const maximum = pair.flat().reduce((best,v) => v/4n>best ? v/4n : best,1n);
        const panel=get("block-rows");
        panel.replaceChildren();
        const marks=[];
        const slots=pair[0].length;
        turn.max=slots;
        for (let i=0;i<2;i++) {
            const title=document.createElement("strong");
            title.textContent=(i?"Second":"First")+" block · ("+[first,second][i].join(", ")+") · "+format(moves[i])+" moves";
            const chart=svg("svg",{viewBox:"0 0 "+(slots*20)+" 86",width:"100%",height:88,
                preserveAspectRatio:"none",role:"img","aria-label":title.textContent});
            chart.append(svg("path",{d:"M0 81H"+slots*20,stroke:"#a1b2ab"}));
            for (const [j,v] of pair[i].entries()) {
                const h=Number((v/4n)*7300n/maximum)/100;
                chart.append(svg("rect",{x:20*j+3,y:81-h,width:14,height:h,fill:i?"#b74c28":"#1a6365"}));
            }
            marks[i]=svg("rect",{y:3,width:18,height:81,fill:"none",stroke:"#172c2e","stroke-width":1.8});
            chart.append(marks[i]);
            panel.append(title,chart);
        }
        turn.oninput = () => {
            const j=Number(turn.value)-1;
            marks.forEach(mark => mark.setAttribute("x",20*j+1));
            const runs=pair.map(g => {
                const laps=g[j]/4n, extra=g[j]%4n;
                return format(laps)+(laps===1n?" square":" squares")+" + "+extra+
                    (extra===1n?" extra left turn":" extra left turns");
            });
            get("turn-counts").textContent="After right turn "+(j+1)+" of "+slots+" · First block — "+runs[0]+" · Second block — "+runs[1];
        };
        turn.oninput();
        get("period-sum").textContent="4 × "+format(squares)+" square circuits + "+(period-4n*squares)+
            " other moves = "+format(period)+" moves.";
    }
    for (const b of document.querySelectorAll("[data-length]")) b.addEventListener("click",() => {
        input.value=b.dataset.length;
        show();
    });
    input.addEventListener("input",show);
    get("exception-lab").hidden=false;
    show();
})();
