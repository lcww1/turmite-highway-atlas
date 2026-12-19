"""Check static atlas navigation, local targets and the scope figures shown to readers."""
import csv
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit
from atlas_navigation import NAV, ROOT, foot, mast, static_pages


class Links(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids, self.refs = set(), []
        self.names = Counter()
        self.feed(path.read_text())

    def handle_starttag(self, name, attrs):
        self.names[name] += 1
        a = dict(attrs)
        if "id" in a:
            self.ids.add(a["id"])
        if name in {"a", "link", "use", "image"} and a.get("href"):
            self.refs.append(a["href"])
        if name in {"img", "script"} and a.get("src"):
            self.refs.append(a["src"])


def rows(name):
    with (ROOT / "data" / name).open() as stream:
        return list(csv.DictReader(stream))


def check():
    static_pages(check=True)
    paths = list(ROOT.glob("*.html")) + list((ROOT / "shapes").glob("*.html"))
    # Search Console requires this plain-text file at the site root.
    verification = ROOT / "google7f9b74e475f9af51.html"
    assert verification.read_bytes() == f"google-site-verification: {verification.name}".encode("ascii")
    html = {p: Links(p) for p in paths if p != verification}
    rules = rows("highways.csv")
    drawings = rows("shapes.csv")
    totals = rows("coverage/by-length.csv")[-1]
    index = ROOT / "index.html"
    guide = (ROOT / "guide.html").read_text()
    studies = (ROOT / "studies.html").read_text()
    landing = index.read_text()
    proof_count = sum(int(totals[key]) for key in ["atlas", "external", "replay", "repetition"])
    assert len(rules) == int(totals["atlas"])
    assert len(drawings) == len(list((ROOT / "shapes").glob("*.html")))
    for n in (len(rules), proof_count, int(totals["rules"])):
        assert f"{n:,}" in guide and f"{n:,}" in landing, n
    for n in (len(drawings), sum(int(r["atlas_traversals"]) for r in drawings)):
        assert f"{n:,}" in landing, n
    for key in ("report", "excluded", "finite"):
        assert f'{int(totals[key]):,}' in guide, key
    for row in rows("coverage/by-length.csv")[:-1]:
        if int(row["report"]):
            assert f'{int(row["report"]):,}' in studies, row["length"]
    html[index].ids.update(r["rule"] for r in rules + rows("sweep/certificates.csv"))
    html[ROOT/"coverage.html"].ids.update(r["rule"] for r in rows("coverage/rules.csv"))
    for sheet in ("thirteen", "fourteen", "fifteen", "sixteen"):
        page = ROOT / (sheet + ".html")
        if page in html:
            words = [r["rule"] for r in rows(sheet + "/certificates.csv")]
            assert all("row-" + word in html[page].ids for word in words)
            html[page].ids.update(words)
    broken = set()
    count = 0
    for path, page in html.items():
        depth = "" if path.parent == ROOT else "../"
        source = path.read_text()
        assert page.names["h1"] == page.names["main"] == 1, path.name
        assert "main" in page.ids and foot(depth) in source, path.name
        assert any(mast(section, depth) in source for section in ("", *(label for label, _ in NAV))), path
        for raw in page.refs:
            url = urlsplit(raw)
            if url.scheme or url.netloc:
                continue
            count += 1
            target = (path.parent / unquote(url.path)).resolve() if url.path else path
            if target.is_dir():
                target /= "index.html"
            if not target.is_file() or (url.fragment and target in html and unquote(url.fragment) not in html[target].ids):
                broken.add((str(path.relative_to(ROOT)), raw))
    print(f"Checked {len(html)} pages and {count:,} local links and assets.")
    if broken:
        for problem in sorted(broken)[:15]:
            print(*problem)
        raise SystemExit(f"{len(broken)} unresolved links")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check()
