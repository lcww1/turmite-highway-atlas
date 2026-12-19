"use strict";

// The callers slice arrays with zero-based offsets. The forms use one-based pages.
function pageJump(onChange) {
    const forms = [...document.querySelectorAll("[data-page-jump]")];
    let current = 0, pages = 0;
    for (const form of forms) {
        const input = form.querySelector("input");
        const message = form.querySelector("[role=alert]");
        const clear = () => {
            input.removeAttribute("aria-invalid");
            message.textContent = "";
        };
        input.addEventListener("input", clear);
        input.addEventListener("focus", () => input.select());
        form.addEventListener("submit", event => {
            event.preventDefault();
            if (!pages) return;
            const n = input.valueAsNumber;
            if (input.validity.badInput || !/^\d+$/.test(input.value) || n < 1 || n > pages) {
                input.setAttribute("aria-invalid", "true");
                message.textContent = "Enter a whole page number from 1 to " + pages + ".";
                input.focus();
                input.select();
                return;
            }
            onChange(n - 1);
        });
        for (const button of form.querySelectorAll("[data-step]")) {
            button.addEventListener("click", () => {
                const requested = current + Number(button.dataset.step);
                if (requested >= 0 && requested < pages) onChange(requested);
            });
        }
    }
    return function update(index, count) {
        pages = count;
        current = Math.max(0, Math.min(index, pages - 1));
        for (const form of forms) {
            form.hidden = pages === 0;
            form.querySelector("[data-step='-1']").disabled = current === 0;
            form.querySelector("[data-step='1']").disabled = current + 1 >= pages;
            const input = form.querySelector("input");
            input.max = Math.max(1, pages);
            input.value = current + 1;
            input.disabled = form.querySelector("[type=submit]").disabled = pages < 2;
            input.removeAttribute("aria-invalid");
            form.querySelector("[role=alert]").textContent = "";
            form.querySelector("[data-pages]").textContent = pages;
            form.querySelector("[role=status]").textContent = pages ? "Page " + (current + 1) + " of " + pages : "";
        }
        return current;
    };
}
