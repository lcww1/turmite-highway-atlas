"use strict";
(() => {
    const get = id => document.getElementById(id);
    const choices = JSON.parse(get("choices24").textContent);
    const slider = get("phase24");
    const buttons = [...get("seeds24").querySelectorAll("button")];
    const dirs = [[0,1],[1,0],[0,-1],[-1,0]];
    const point = (x,y) => (188+29*x)+","+(134-29*y);
    const svg = (parent,tag,attrs) => {
        const node = document.createElementNS("http://www.w3.org/2000/svg",tag);
        for (const [k,v] of Object.entries(attrs)) node.setAttribute(k,v);
        parent.append(node);
        return node;
    };
    function trace([boundary,expected,cells]) {
        const tape = new Map(cells.map(([x,y,c])=>[x+","+y,c]));
        const pair = [];
        let x=0,y=0,h=1,phase=0;
        for (const length of [boundary,332-boundary]) {
            const ox=x,oy=y,rows=[];
            for (let i=0;i<length;i++) {
                const key=x+","+y;
                const read=tape.get(key)||0, turn="LLLRL"[read];
                rows.push({x:x-ox,y:y-oy,h,read,turn});
                if (turn!==expected[phase++]) throw new Error("Different physical turn");
                h=(h+(turn==="R"?1:3))%4;
                tape.set(key,(read+1)%5);
                x+=dirs[h][0];y+=dirs[h][1];
            }
            if (x!==ox+1||y!==oy+1||h!==1) throw new Error("Block did not close");
            rows.push({x:1,y:1,h});
            pair.push(rows);
        }
        return pair;
    }
    function panel(prefix,rows,colour,first) {
        const graph=get(prefix+"24"), value=get(prefix+"-value");
        graph.replaceChildren();
        const length=rows.length-1;
        const label=(first?"First":"Second")+" block · "+length+" moves";
        get(prefix+"-title").textContent=label;
        const path=rows.map(({x,y})=>point(x,y));
        for (let i=-5;i<=5;i++) {
            svg(graph,"line",{x1:188+29*i,x2:188+29*i,y1:18,y2:290,stroke:"#e0e2d9"});
        }
        for (let i=-5;i<=3;i++) {
            svg(graph,"line",{x1:23,x2:353,y1:134-29*i,y2:134-29*i,stroke:"#e0e2d9"});
        }
        svg(graph,"polyline",{points:path.join(" "),stroke:"#bdc9c4",fill:"none","stroke-width":4,"stroke-linejoin":"round"});
        const ink=svg(graph,"polyline",{stroke:colour,fill:"none","stroke-width":5,"stroke-linejoin":"round","stroke-linecap":"round"});
        svg(graph,"circle",{cx:188,cy:134,r:6,fill:"#fffdf7",stroke:"#173438","stroke-width":2});
        const arrow=svg(graph,"path",{d:"M 0 -15 L 10 9 L 0 5 L -10 9 Z",fill:"#182f32",stroke:"#fffdf7","stroke-width":2});
        const marker=svg(graph,"circle",{r:7,stroke:colour,fill:"#fffdf7","stroke-width":3});
        const preview=svg(graph,"line",{stroke:colour,"stroke-width":3,"stroke-dasharray":"3 2"});
        return step => {
            const i=Math.min(step,length),{x,y,h,read,turn}=rows[i];
            ink.setAttribute("points",path.slice(0,i+1).join(" "));
            arrow.setAttribute("transform","translate("+point(x,y)+") rotate("+90*h+")");
            for (const node of [marker,preview]) node.style.display=i<length?"":"none";
            if (i<length) {
                const a=188+29*rows[i+1].x,b=134-29*rows[i+1].y;
                marker.setAttribute("cx",a);marker.setAttribute("cy",b);
                for (const [k,v] of Object.entries({x1:188+29*x,y1:134-29*y,x2:a,y2:b})) preview.setAttribute(k,v);
            }
            value.textContent=i+" / "+length+" moves · "+(i===length?"Block complete":
                "Read "+read+" · Turn "+(i+1)+" goes "+(turn==="R"?"right":"left"));
            graph.setAttribute("aria-label",label+". "+value.textContent);
        };
    }
    let draw, difference;
    function choose(c) {
        const pair=trace(choices[c]);
        const views=[panel("left",pair[0],"#14676a",true),panel("right",pair[1],"#b44821",false)];
        difference=pair[0].findIndex((r,j)=>r.turn!==pair[1][j].turn);
        slider.max=Math.max(...pair.map(rows=>rows.length-1));
        slider.value=difference;
        for (const b of buttons) b.setAttribute("aria-pressed",Number(b.dataset.c)===c);
        const link=get("seed24");
        link.href="data/family-24/seed"+c+".json";
        link.textContent="Download seed (0, 1, "+c+")";
        draw=()=>{
            const j=Number(slider.value);
            for (const view of views) view(j);
            get("prev24").disabled=j===0;
            get("next24").disabled=j===Number(slider.max);
            const a=pair[0][j]?.turn,b=pair[1][j]?.turn;
            get("note24").textContent="(0, 1, "+c+") → (0, 0, "+(3-c)+"). "+
                (j===difference?"First difference. The heads arrive at the same local cell and turn in opposite directions.":
                a&&b?(a===b?"Both turn "+(a==="R"?"right.":"left."):"The turns differ."):
                !a&&!b?"Both blocks finish one cell east and one north of their starts.":"The shorter block has finished.");
        };
        draw();
    }
    for (const b of buttons) b.onclick=()=>choose(Number(b.dataset.c));
    slider.oninput=()=>draw();
    for (const [id,target] of [["prev",()=>+slider.value-1],["next",()=>+slider.value+1],
                                 ["diff",()=>difference],["end",()=>slider.max]]) {
        get(id+"24").onclick=()=>{slider.value=target();draw();};
    }
    function loadOrder() {
        const key = /^#order([0-3])$/.exec(location.hash);
        choose(key ? Number(key[1]) : 0);
    }
    loadOrder();
    window.addEventListener("hashchange", () => {
        if (/^#order[0-3]$/.test(location.hash)) loadOrder();
    });
    get("lab24").hidden=false;
})();
