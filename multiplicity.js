(() => {
    const get = id => document.getElementById(id);
    const fmt = n => Number(n).toLocaleString("en-GB");
    const lengths = [...get("freq-picks").children], choices = [...get("switch-picks").children];
    const rows = JSON.parse(get("switch-data").textContent);
    function length(n) {
        for (const b of lengths) b.setAttribute("aria-pressed", String(+b.dataset.length === n));
        const peak = 6*n-3;
        let sum = 0;
        for (const bar of get("stripe").querySelectorAll("[data-slope]")) {
            const v = n*Number(bar.dataset.slope) + Number(bar.dataset.offset);
            sum += 2*v;
            bar.querySelector("strong").textContent = fmt(v);
            bar.querySelector("b").style.width = (100*v/peak)+"%";
        }
        get("peak-readout").textContent = "At length "+n+", a cell on diagonal −1 receives "+fmt(peak)+" departures.";
        get("freq-sum").textContent = fmt(sum);
    }
    function show(i) {
        const r = rows[i], t = +r.switch;
        for (const b of choices) b.setAttribute("aria-pressed",String(+b.dataset.switch === i));
        get("clock-detail").textContent = "At ("+r.x+", "+r.y+"), the head faces "+
            ["north","east","south","west"][+r.heading]+" and reads "+r.read+". The original path would begin repeating "+fmt(+r.path-t)+" moves later.";
        get("before-title").textContent = "Switch at "+fmt(t);
        get("after-title").textContent = "Switch at "+fmt(t+1);
        get("change-now").textContent = "The turn changes from "+r.old+" to "+r.new+". The new order is certified at "+fmt(r.witness)+".";
        get("change-later").textContent = "The original turn stands. No later move reads the suffix.";
        for (const [name,c] of [["before-link",r.destination],["after-link",r.c]]) {
            get(name).href = "family24.html#order"+c;
            get(name).textContent = "View "+choices[c].textContent;
        }
        get("suffix-original").textContent = r.rule.slice(29);
        get("suffix-new").textContent = r.replacement.slice(29);
    }
    for (const b of lengths) b.onclick = () => length(+b.dataset.length);
    for (const b of choices) b.onclick = () => show(+b.dataset.switch);
    length(5);
    show(0);
    get("switch-panel").hidden = false;
})();
