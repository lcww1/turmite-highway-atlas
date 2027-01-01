"""Shared static navigation. Keep links usable with scripts disabled."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/lcww1/turmite-highway-atlas"
NAV = (("Rules", "index.html#catalogue"), ("Drawings", "shapes.html"),
       ("Coverage", "coverage.html"), ("Open problems", "open-problems.html"),
       ("Studies", "studies.html"), ("Guide", "guide.html"))


def mast(section, depth=""):
    links = []
    for label, path in NAV:
        active = ' aria-current="page"' if section == label else ''
        links.append(f'<a href="{depth}{path}"{active}>{label}</a>')
    return f'''<a class="skip-atlas" href="#main">Skip to content</a>
<header class="atlas-head"><div class="mast-inner">
<a href="{depth}index.html" class="atlas-brand"><svg width="33" height="33" viewBox="0 0 32 32" aria-hidden="true"><path d="M2 13H7V3H17V8H12V18H22V13H17V23H27V18H22V28H30" fill="none" stroke="currentColor" stroke-width="2.3"/><circle cx="29" cy="28" r="3" fill="#c44b21"/></svg>Turmite Highway Atlas</a>
<nav aria-label="Atlas">{"".join(links)}</nav></div></header>'''


def foot(depth=""):
    return f'''<footer class="atlas-foot"><div class="mast-inner"><a href="{depth}index.html">Turmite Highway Atlas</a>
<div><a href="{depth}guide.html#methods">Methods &amp; data</a>
<a href="{REPO}/blob/main/SOURCES.md">Sources</a>
<a href="https://lcww1.github.io/turmite-field-atlas/">Field Atlas</a>
<a href="https://github.com/lcww1/turmite-lean">TurmiteLean</a>
<a href="{REPO}">GitHub ↗</a></div></div></footer>'''


def static_pages(check=False):
    # Pages with individually written bodies use these two pairs of markers.
    for name, section in (("index", ""), ("guide", "Guide"), ("studies", "Studies"),
                          ("covers", "Studies"), ("paths437", "Studies"),
                          ("minima", "Studies"), ("loss260", "Studies"), ("paths427", "Studies"),
                          ("residues", "Studies"), ("waits", "Studies"), ("paths418", "Studies"),
                          ("peak10", "Studies"), ("peak5", "Studies"), ("paths403", "Studies"),
                          ("switch56", "Studies"), ("paths368", "Studies"),
                          ("switch48", "Studies"), ("paths348", "Studies"),
                          ("ray-losses", "Studies"), ("paths331", "Studies"),
                          ("joint-losses", "Studies"), ("paths311", "Studies"),
                          ("corner-losses", "Studies"), ("paths289", "Studies"),
                          ("extreme-visits", "Studies"), ("paths264", "Studies"),
                          ("corner-history", "Studies"), ("paths237", "Studies"), ("drift-lines", "Studies"),
                          ("opposite", "Studies"), ("paths218", "Studies"), ("site-runs", "Studies"),
                          ("gap726", "Studies"), ("paths200", "Studies"),
                          ("marked196", "Studies"), ("paths184", "Studies"),
                          ("return60", "Studies"), ("paths154", "Studies"),
                          ("returns", "Studies"), ("paths128", "Studies"),
                          ("hundred", "Studies"), ("short62", "Studies"), ("short-highways", "Studies"), ("llrlrl", "Studies"),
                          ("coverage-notes", "Coverage")):
        path = ROOT / (name + ".html")
        html = path.read_text()
        for marker, content in (("mast", mast(section)), ("foot", foot())):
            start, end = f'<!-- {marker} -->', f'<!-- /{marker} -->'
            html, n = re.subn(start + ".*?" + end, start + content + end, html, flags=re.S)
            assert n == 1, path
        if check:
            assert html == path.read_text(), path
        else:
            path.write_text(html)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    static_pages(parser.parse_args().check)
