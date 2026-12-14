"use strict";
(() => {
    const range = document.getElementById("periods");
    const copies = document.querySelectorAll("#repeats use");
    const head = document.getElementById("ant");
    function draw() {
        const n = Number(range.value);
        copies.forEach((copy, i) => copy.setAttribute("visibility", i < n ? "visible" : "hidden"));
        head.setAttribute("cx", 300 + 12*n);
        head.setAttribute("cy", 96 + 12*n);
        const text = (9976 + 104*n).toLocaleString("en-GB") + " moves";
        document.getElementById("move-total").textContent = text;
        document.getElementById("repeat-total").value = n;
        range.setAttribute("aria-valuetext", n + (n===1 ? " repeat, " : " repeats, ") + text);
    }
    document.getElementById("repeat-controls").hidden = false;
    range.addEventListener("input", draw);
    draw();
})();
