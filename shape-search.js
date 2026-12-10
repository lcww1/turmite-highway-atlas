"use strict";
const shapeSearch = document.getElementById("shape-search");
const shapeCards = [...document.querySelectorAll(".drawing-grid article")];
const shapeCount = document.getElementById("shape-count");
function filterDrawings() {
    const query = shapeSearch.value.trim().toUpperCase().replaceAll(",", "");
    let visible = 0;
    for (const card of shapeCards) {
        const terms = /^\d+$/.test(query) ? card.dataset.periods : card.dataset.words;
        const match = !query || terms.split(" ").includes(query);
        card.hidden = !match;
        if (match) visible++;
    }
    shapeCount.textContent = visible === 1 ? "1 drawing" : visible + " drawings";
}
shapeSearch.closest(".shape-search").hidden = false;
shapeSearch.addEventListener("input", filterDrawings);
filterDrawings();
