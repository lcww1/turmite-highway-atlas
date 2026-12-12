(() => {
    "use strict";
    const root = document.getElementById("departures");
    const [start, period, visits] = JSON.parse(document.getElementById("depart-data").textContent);
    const buttons = [], headings = ["north", "east", "south", "west"];
    const get = cls => root.querySelector("." + cls);
    function choose(i) {
        const [copy, phase, turn, h, a, b] = visits[i];
        const out = (h + (turn === "R" ? 1 : 3)) % 4;
        buttons.forEach((button,j) => button.setAttribute("aria-pressed",String(i === j)));
        get("arrive").setAttribute("transform","rotate(" + h*90 + ")");
        get("leave").setAttribute("transform","rotate(" + out*90 + ")");
        get("depart-action").textContent = "Visit " + (i+1) + " · " + (turn === "L" ? "Left" : "Right") +
            " from " + headings[h] + " to " + headings[out];
        const step = start + copy*period + phase;
        get("depart-clock").textContent = step.toLocaleString("en-US") + " moves completed · phase " + phase;
        get("depart-values").querySelectorAll("b").forEach((el,j) => {
            const read = j ? b : a;
            el.textContent = read + " → " + (read+1) % (j ? 16 : 8);
        });
    }
    for (let copy=0; copy<3; ++copy) {
        const row = document.createElement("div");
        const label = document.createElement("span");
        label.textContent = "Period " + (copy+1);
        row.append(label);
        visits.forEach(([k,,turn],i) => {
            if (copy !== k) return;
            const button = document.createElement("button");
            button.type = "button";
            button.textContent = turn;
            button.setAttribute("aria-label","Visit " + (i+1) + (turn === "L" ? ", left" : ", right"));
            button.addEventListener("click",() => choose(i));
            row.append(button);
            buttons.push(button);
        });
        get("depart-steps").append(row);
    }
    choose(8);
    get("depart-inspector").hidden = false;
})();
