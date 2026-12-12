// The walks share a coordinate frame. Each starts facing west at phase zero.
(() => {
    "use strict";
    const root = document.querySelector("#comparison");
    const cycles = JSON.parse(document.getElementById("walk-cycles").textContent);
    const vectors = [[0,1],[1,0],[0,-1],[-1,0]], names = ["N","E","S","W"];
    function walk(turns) {
        let h = 3, x = 0, y = 0;
        const pts = [[x,y]], directions = [];
        for (const t of turns + turns.slice(0, 2)) {
            h = (h + (t === "R" ? 1 : 3)) % 4;
            directions.push(names[h]);
            x += vectors[h][0];
            y += vectors[h][1];
            pts.push([x,y]);
        }
        return {pts, directions};
    }
    const paths = cycles.map(walk), points = paths.flatMap(p => p.pts);
    const bounds = [0,1].map(j => {
        const vs = points.map(p => p[j]);
        return [Math.min(...vs), Math.max(...vs)];
    });
    const scale = Math.min(380/(bounds[0][1]-bounds[0][0]), 260/(bounds[1][1]-bounds[1][0]));
    const center = bounds.map(([lo,hi]) => (lo+hi)/2);
    function plot([x,y]) {
        return [210 + (x-center[0])*scale, 148 - (y-center[1])*scale];
    }
    const range = document.getElementById("walk-start");
    function add(svg, tag, attrs) {
        const el = document.createElementNS("http://www.w3.org/2000/svg",tag);
        for (const [key,v] of Object.entries(attrs)) el.setAttribute(key,v);
        svg.append(el);
        return el;
    }
    const panels = [...root.querySelectorAll("figure")].map((figure,i) => {
        const {pts,directions} = paths[i], svg = figure.querySelector("svg");
        const points = pts.map(plot), color = i ? "#b13e18" : "#076d75";
        const route = (p, stroke, width) => add(svg,"polyline",{
            points:p.join(" "), fill:"none", stroke, "stroke-width":width,
            "stroke-linejoin":"round","stroke-linecap":"round"
        });
        route(points.slice(0,565),"#c5cfca",2);
        const halo = route([], "#fcfbf7",10), line = route([],color,5);
        const dots = [0,1].map(j => add(svg,"circle",{r:5.3,fill:j?color:"#fff",stroke:color,"stroke-width":2.6}));
        return start => {
            const path = points.slice(start,start+4).join(" ");
            for (const el of [halo,line]) el.setAttribute("points",path);
            dots.forEach((dot,j) => {
                const [x,y] = points[start+3*j];
                dot.setAttribute("cx",x);
                dot.setAttribute("cy",y);
            });
            const seq = directions.slice(start,start+3).join(" → ");
            figure.querySelector("span").textContent = seq;
            svg.setAttribute("aria-label","Phase " + start + ", " + seq + " from (" + pts[start] +
                ") to (" + pts[start+3] + "), relative to the shared origin.");
        };
    });
    function update() {
        const k = Number(range.value);
        for (const render of panels) render(k);
        document.getElementById("walk-phase").value = k;
        const distance = ([x,y],[a,b]) => Math.abs(a-x) + Math.abs(b-y);
        const gap = i => distance(paths[0].pts[i],paths[1].pts[i]);
        const count = n => n === 0 ? "together" : n + " grid steps apart";
        document.getElementById("walk-result").textContent =
            "The ants start " + count(gap(k)) + " and finish " + count(gap(k+3)) + ".";
        for (const btn of root.querySelectorAll("button"))
            btn.setAttribute("aria-pressed", String(k === Number(btn.dataset.start)));
    }
    range.addEventListener("input",update);
    for (const button of root.querySelectorAll("button")) {
        button.addEventListener("click",() => { range.value = button.dataset.start; update(); });
    }
    update();
    root.querySelector(".walk-controls").hidden = false;
})();
