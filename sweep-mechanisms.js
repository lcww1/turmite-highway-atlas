// Tables and evidence links remain visible without scripting.
(() => {
  "use strict";
  const find = sel => document.querySelector(sel);
  function element(tag, text, cls) {
    const e = document.createElement(tag);
    if (text != null) e.textContent = text;
    if (cls) e.className = cls;
    return e;
  }
  function choose(selector, key, fn) {
    const buttons = [...document.querySelectorAll(selector)];
    function select(b) {
      buttons.forEach(other => other.setAttribute("aria-pressed", String(other === b)));
      fn(b.dataset[key]);
    }
    for (const b of buttons) b.addEventListener("click", () => select(b));
    select(buttons.find(b => b.getAttribute("aria-pressed") === "true"));
  }
  const words = {N:"north", S:"south", E:"east", W:"west"};
  const number = value => Number(value).toLocaleString("en-US");
  const turns = "LLRLRRLLLRLLLLLLLLL";
  const events = window.sweepDepartures;
  if (events && events.length === 6) {
    function render(node, label, e) {
      const turn = turns[Number(e.old)] === "L" ? "left" : "right";
      node.replaceChildren(
        element("span", label + " · column " + number(e.source), "overline"),
        element("span", e.old, "colour"),
        element("strong", "Turn " + turn + " to face " + words[e.outgoing]),
        element("span", "Facing " + words[e.incoming] + " · write " + (Number(e.old)+1)),
        element("span", "Site (" + number(e.u) + ", " + number(e.v) + ")"),
        element("span", "Move " + number(e.time), "clock")
      );
    }
    const notes = [
      "Both heads read 4, turn right and leave colour 5 at their first site.",
      "The earlier path comes back to that site and writes 6. The later one visits a cell 49,152 rows lower. It writes 5 there and leaves its first site unchanged.",
      "Back at the first site, the earlier path reads 6 and turns left. The later path reads 5 and turns right. This is the first different turn of the upper excursion."
    ];
    choose("button[data-step]", "step", value => {
      const i = Number(value);
      render(find("#earlier"),"Earlier",events[i]);
      render(find("#later"),"Later",events[3+i]);
      find("#outcome").textContent = notes[i];
    });
    find("#record").open = false;
    find(".actions").hidden = false;
    find(".observation").hidden = false;
  }
  // Strict tails of L(t) > floor(c sqrt(t)). At an atom, compare the
  // lower-order integer clock terms. See shell-16.json and shell-18.json.
  const notes = {
    "2": "The rectangle and the 18-letter start discover new sites at the same rate. Here the rectangle misses twice as many reads.",
    "4": "At this exact threshold the rectangle and the 18-letter start agree. Shorter and longer windows separate them.",
    "6": "The rectangle's missed fraction tends to zero. Rare long returns near a corner can still occur.",
    "peak": "At the upper threshold for the 16-letter walk, 13 out of 720 reads are missed in the limit.",
    "8": "At this exact threshold the 18-letter walk still misses 19 out of 128 reads in the limit. A zero limiting fraction on the other walks allows rare misses."
  };
  choose("button[data-cut]", "cut", key => {
    const c = key === "peak" ? 4*Math.sqrt(3) : Number(key);
    const rates = [
      ["16 letters",key === "peak" ? 13/720 : c>4*Math.sqrt(3) ? 0 : 5/12-c/(12*Math.sqrt(3))],
      ["18 letters",c===8 ? 19/128 : 3/8],
      ["LLRRRL rectangle",c<4 ? 3/4 : c===4 ? 3/8 : 0]
    ];
    const chart = find("#bars");
    chart.replaceChildren();
    for (const [label,rate] of rates) {
      const row = element("div",null,"meter");
      const track = element("span",null,"track");
      const bar = element("i");
      bar.style.width = (100*rate)+"%";
      track.append(bar);
      row.append(element("span",label),track,element("b", (rate*100).toFixed(2)+"%"));
      chart.append(row);
    }
    find("#interpret").textContent = notes[key];
  });
  find(".windows").hidden = false;
})();
