(() => {
  const buttons = [...document.querySelectorAll("#cross-bars button")];
  function show(button, index) {
    buttons.forEach(b => b.setAttribute("aria-pressed", String(b===button)));
    const [a,b,c] = button.dataset.cross.split(",").map(Number);
    document.getElementById("cross-count").textContent =
      "Gap "+(index+1)+" · "+a+", "+b+" and "+c+" crossings · "+
      (c===a ? "equal counts for 620 and 268" :
       Math.abs(c-a)+(c>a ? " more" : " fewer")+" for 620 than for 268");
  }
  buttons.forEach((button,i) => button.addEventListener("click",()=>show(button,i)));
  document.getElementById("cross-tool").hidden=false;
  show(buttons[6],6);
})();
