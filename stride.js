(() => {
    "use strict";
    const root = document.getElementById("stride");
    const values = JSON.parse(document.getElementById("stride-data").textContent);
    const buttons = [...root.querySelectorAll("button")];
    const slider = root.querySelector("input");
    const bars = document.getElementById("stride-bars");
    let mode = 0;
    function draw() {
        const j = Number(slider.value)-1;
        const deltas = values[2].map((n,i)=>2*(n-values[mode][i]));
        const gains = deltas.reduce((sum,v)=>sum+Math.max(0,v),0);
        const losses = deltas.reduce((sum,v)=>sum-Math.min(0,v),0);
        buttons.forEach((b,i)=>b.setAttribute("aria-pressed",String(mode===i)));
        document.getElementById("stride-total").textContent =
            "The 1,772-move walk adds " + gains + " crossings and removes " + losses + ", giving " + (gains-losses) + " extra moves.";
        bars.replaceChildren(...deltas.map((d,i)=>{
            const pair = document.createElement("div");
            if(i===j) pair.className="selected";
            for(const k of [mode,2]){
                const bar=document.createElement("span");
                bar.style.height=values[k][i]+"%";
                pair.append(bar);
            }
            pair.onclick=()=>{slider.value=i+1;draw();};
            return pair;
        }));
        const out = document.getElementById("stride-gap");
        out.replaceChildren("Gap "+(j+1)+" · ");
        const old = document.createElement("b"), newer = document.createElement("b");
        old.textContent = (mode===0?"3 × 484":"3 × 488")+" gives "+values[mode][j];
        newer.textContent = "1,772 gives "+values[2][j];
        out.append(old," and ",newer," crossings per edge. Change over both edges "+(deltas[j]>0?"+":"")+deltas[j]+".");
    }
    buttons.forEach((b,i)=>b.addEventListener("click",()=>{mode=i;draw();}));
    slider.addEventListener("input",draw);
    draw();
    root.hidden=false;
})();
