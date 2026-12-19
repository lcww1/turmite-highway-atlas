"""Accessible controls for the two ends of a list. Shared with static HTML generation."""


def controls(place, previous="previous"):
    prefix = "top-" if place == "top" else ""
    label = "above" if prefix else "below"
    return f'''<form class="page-jump" data-page-jump aria-label="Page controls {label} results" novalidate hidden>
<button type="button" id="{prefix}{previous}" data-step="-1">← Previous</button>
<div class="jump-field"><label>Page <input type="number" min="1" step="1" inputmode="numeric" required autocomplete="off" aria-describedby="{prefix}page-limit {prefix}page-error"></label>
<span id="{prefix}page-limit">of <span data-pages></span></span><button type="submit">Go</button></div>
<button type="button" id="{prefix}next" data-step="1">Next →</button>
<span id="{prefix}page" role="status"></span><span id="{prefix}page-error" role="alert"></span></form>'''


def insert_controls(html, previous="previous"):
    for place in ("top", "bottom"):
        marker = f"<!-- pager-{place} -->"
        end = f"<!-- /pager-{place} -->"
        if html.count(marker) != 1 or html.count(end) != 1 or html.index(end) < html.index(marker):
            raise ValueError(f"Expected one {place} pager")
        html = html.split(marker)[0] + marker + "\n" + controls(place, previous) + "\n" + end + html.split(end)[1]
    return html
