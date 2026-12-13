(() => {
    "use strict";
    const el = document.getElementById("half-view");
    const [points, groups] = JSON.parse(document.getElementById("half-data").textContent);
    const svg = el.querySelector("svg");
    const buttons = [...el.querySelectorAll("button")];
    const xs = points.map(p => p[0]), ys = points.map(p => -p[1]);
    svg.setAttribute("viewBox", [Math.min(...xs)-2, Math.min(...ys)-1,
        Math.max(...xs)-Math.min(...xs)+3, Math.max(...ys)-Math.min(...ys)+5].join(" "));
    function draw(tag, attrs) {
        const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
        for (const [k,v] of Object.entries(attrs)) node.setAttribute(k,v);
        svg.append(node);
    }
    function show(i) {
        buttons.forEach((b,j) => b.setAttribute("aria-pressed",String(i===j)));
        const phase = groups[i][0];
        const [x,y] = points[phase], [u,v] = points[phase+1];
        svg.replaceChildren();
        draw("polyline",{points:points.map(([x,y])=>x+","+(-y)).join(" "),stroke:"#7a9893","stroke-width":0.11,fill:"none"});
        draw("line",{x1:(x+u)/2,y1:-(y+v)/2,x2:(x+u)/2-1,y2:3-(y+v)/2,stroke:"#21466d","stroke-width":0.065});
        draw("line",{x1:x,y1:-y,x2:u,y2:-v,stroke:"#bd4826","stroke-width":0.33,"stroke-linecap":"round"});
        draw("line",{x1:x-1,y1:3-y,x2:u-1,y2:3-v,stroke:"#154b8a","stroke-width":0.31,"stroke-dasharray":"0.21 0.16"});
        const pt = (x,y) => "(" + x + ", " + y + ")";
        document.getElementById("half-label").textContent = "Phase " + phase + " · " +
            pt(x,y) + " → " + pt(u,v) + ". Missing after the shift · " +
            pt(x-1,y-3) + " → " + pt(u-1,v-3) + ".";
    }
    buttons.forEach((b,i)=>b.addEventListener("click",()=>show(i)));
    show(0);
    el.hidden = false;
})();
