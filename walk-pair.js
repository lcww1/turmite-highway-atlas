(() => {
    "use strict";
    const el = document.querySelector(".walk-pair");
    const paths = JSON.parse(document.getElementById("walk-data").textContent);
    const slider = el.querySelector("input");
    const points = p => p.map(([x,y]) => x + "," + (-y)).join(" ");
    const panels = [...el.querySelectorAll("svg")].map((svg,i) => {
        function add(tag, attrs) {
            const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
            for (const [key,value] of Object.entries(attrs)) node.setAttribute(key,value);
            svg.append(node);
            return node;
        }
        const path = paths[i];
        add("polyline", {points:points(path), stroke:"#c4d5d2","stroke-width":0.11, fill:"none"});
        const tail = add("polyline", {stroke:"#17575e","stroke-width":0.18, fill:"none"});
        const head = add("circle", {r:0.32, fill:"#bd4826",stroke:"#fff","stroke-width":0.07});
        return t => {
            const [x,y] = path[t];
            tail.setAttribute("points",points(path.slice(Math.max(0,t-12),t+1)));
            head.setAttribute("cx",x);
            head.setAttribute("cy",-y);
            const phase = (t + (i ? 221 : 183)) % 484;
            svg.nextElementSibling.textContent = "(" + x + ", " + y + ") · phase " + phase;
        };
    });
    const buttons = [...el.querySelectorAll("button")];
    function show() {
        const t = Number(slider.value);
        panels.forEach(draw => draw(t));
        const same = paths[0][t].every((v,i) => v === paths[1][t][i]);
        el.querySelector(".walk-status").textContent = "Move " + t + " of 484 · " +
            (t <= 242 ? "Matching paths" : same ? "Same position" : "Different positions");
        buttons[0].disabled = t === 0;
        buttons[1].disabled = t === 484;
    }
    buttons.forEach(b => b.addEventListener("click", () => {
        slider.value = b.dataset.time ?? (Number(slider.value) + Number(b.dataset.step));
        show();
    }));
    slider.addEventListener("input",show);
    show();
    el.hidden = false;
})();
