// One gap is the right turn followed by all left moves up to the next right turn.
(() => {
    "use strict";
    const panel = document.querySelector("#single-right");
    const records = JSON.parse(panel.querySelector("#sr-data").textContent);
    const select = panel.querySelector("input"), svg = panel.querySelector("svg");
    const buttons = [...panel.querySelectorAll("button")];
    const bars = panel.querySelector(".sr-bars");
    const scale = Math.max(...records.flatMap(r => r.runs.map(g => Math.floor(g / 4))));
    const ns = "http://www.w3.org/2000/svg";
    function add(name, attributes) {
        const node = document.createElementNS(ns, name);
        for (const [key, value] of Object.entries(attributes)) node.setAttribute(key, value);
        svg.append(node);
    }
    let current;
    function draw() {
        const selected = Number(select.value) - 1;
        const g = current.runs[selected], loops = Math.floor(g / 4), rest = g % 4;
        panel.querySelector(".sr-step").textContent = "Right turn " + (selected+1) + " of 42 · " +
            g + " left " + (g === 1 ? "turn" : "turns") + " follow" + (g === 1 ? "s" : "") + ". " +
            loops + (loops === 1 ? " square" : " squares") + " and " + rest + (rest === 1 ? " extra step." : " extra steps.");
        [...bars.children].forEach((bar, i) => bar.classList.toggle("active", i === selected));

        // Construct the aligned route from the trace, retaining only one copy
        // of a complete loop when painting a repeated edge.
        let x = 0, y = 0, heading = 0;
        const path = [[x, y]], residue = [[x, y]], choice = [];
        function step(turn, keep, highlight) {
            heading = (heading + turn + 4) % 4;
            x += [0,1,0,-1][heading];
            y += [-1,0,1,0][heading];
            path.push([x, y]);
            if (keep) residue.push([x, y]);
            if (highlight) choice.push([x, y]);
        }
        current.runs.forEach((length, i) => {
            const chosen = i === selected;
            if (chosen) choice.push([x, y]);
            step(1, true, chosen);
            if (length >= 4) for (let k = 0; k < 4; k++) step(-1, false, chosen);
            for (let k = 0; k < length % 4; k++) step(-1, true, chosen);
        });
        const xs = path.map(p => p[0]), ys = path.map(p => p[1]);
        const mid = v => (Math.min(...v) + Math.max(...v)) / 2;
        const unit = Math.min(276/(Math.max(...xs)-Math.min(...xs)), 220/(Math.max(...ys)-Math.min(...ys)));
        const point = ([a, b]) => [160 + (a-mid(xs))*unit, 130 + (b-mid(ys))*unit];
        svg.replaceChildren();
        function line(seq, color, width) {
            add("polyline", {points:seq.map(point).join(" "), stroke:color, "stroke-width":width,
                fill:"none", "stroke-linejoin":"round", "stroke-linecap":"round"});
        }
        line(path, "#bdcfc9", 3);
        line(residue, "#16686d", 3);
        line(choice, "#ca4b24", 5);
        const [a,b] = point(choice[0]);
        add("circle", {cx:a, cy:b, r:5, fill:"#fff", stroke:"#a23618", "stroke-width":2});
        const [c,d] = point(choice.at(-1));
        add("circle", {cx:c, cy:d, r:4, fill:"#a23618"});
    }
    function show(i) {
        current = records[i];
        buttons.forEach((button, j) => button.setAttribute("aria-pressed", String(i === j)));
        const link = panel.querySelector("#sr-word");
        link.href = current.word.length > 16 ? "../single-right.html#n" + current.word.length : "../index.html#" + current.word;
        link.textContent = current.word;
        const loops = current.runs.map(n => Math.floor(n/4));
        panel.querySelector(".sr-formula").textContent = current.period + " moves = 68 + 4 × " +
            loops.reduce((a, b) => a+b, 0);
        panel.querySelectorAll("tr[data-length]").forEach(row =>
            row.classList.toggle("active", Number(row.dataset.length) === current.word.length));
        bars.replaceChildren(...loops.map(k => {
            const bar = document.createElement("span");
            bar.style.height = (3 + 97*k/scale) + "%";
            return bar;
        }));
        draw();
    }
    buttons.forEach((button,i) => button.addEventListener("click", () => show(i)));
    select.addEventListener("input", draw);
    bars.addEventListener("click", event => {
        const rect = bars.getBoundingClientRect();
        select.value = 1 + Math.floor(42*(event.clientX-rect.left)/rect.width);
        draw();
    });
    select.value = 1 + records[1].runs.indexOf(Math.max(...records[1].runs));
    show(1);
    panel.querySelector(".sr-console").hidden = false;
})();
