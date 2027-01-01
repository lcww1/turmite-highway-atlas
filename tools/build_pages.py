"""Stage the web edition. The repository and tagged ZIP hold the complete archive."""
from pathlib import Path
import argparse
import re
from os import environ
import shutil
import subprocess
from urllib.parse import unquote, urlsplit
from check_navigation import Links, ROOT

REMOTE_PERIOD = 1132


def plan():
    files = {Path(f) for f in subprocess.check_output(
        ["git", "ls-files", "-z"], cwd=ROOT, text=True).split("\0") if f}
    selected = set()
    for path in files:
        if path.suffix != ".html" or path.parts[0] == "tools":
            continue
        selected.add(path)
        for ref in Links(ROOT / path).refs:
            link = urlsplit(ref)
            if link.scheme or link.netloc or not link.path:
                continue
            target = (ROOT / path.parent / unquote(link.path)).resolve().relative_to(ROOT)
            if target not in files:
                raise ValueError(f"Missing link from {path} to {target}")
            selected.add(target)
    # Keep dynamic downloads, scripts, illustrations and machine-readable indexes.
    for path in files:
        if path.suffix in {".css", ".svg", ".ico", ".js", ".png", ".lean", ".xml", ".json", ".zip"}:
            selected.add(path)
        if path.suffix == ".txt" and path.with_suffix(".lean") in files:
            selected.add(path)
        if path.name in {"trace.csv", "window.csv", "lengths.csv", "bounds.csv", "prefixes.csv"}:
            selected.add(path)
        if path.name.startswith("fixed") and path.suffix == ".csv":
            selected.add(path)
        if path.parent == Path(".") and path.suffix == ".md":
            selected.add(path)
        if path.parts[0] == "data" and path.parts[1] != "family-24" and path.parts[:3] not in {
            ("data", "sweep", "inventory"), ("data", "sweep", "single-right")
        }:
            selected.add(path)
        if path.parts[0] in {"LICENSE", "LICENSES", "CITATION.cff", "robots.txt"}:
            selected.add(path)
    return {p for p in selected if p.parts[:2] != ("data", "family-24") or
            not re.fullmatch(r"period-\d+", p.parts[2]) or int(p.parts[2][7:]) < REMOTE_PERIOD}


def archive_base():
    commit = environ.get("GITHUB_SHA") or subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("Expected a complete Git revision")
    return "https://raw.githubusercontent.com/lcww1/turmite-highway-atlas/" + commit + "/"


def web_html(src, base):
    # Data links in the offline ZIP remain relative. Keep the deployed site
    # and the associated large evidence folders on the same revision.
    html = src.read_text()
    def asset(m):
        kind, path, period = m.groups()
        if int(period) < REMOTE_PERIOD:
            return m.group(0)
        return kind + base + path
    html = re.sub(r'((?:href|src)=")(?:[.][.]/)?(data/family-24/period-(\d+)/)', asset, html)
    study = re.fullmatch(r"period(\d+)\.html", src.name)
    if src.name == "realisation.html" or (study and int(study[1]) >= REMOTE_PERIOD):
        html = html.replace('src="realisation.js"', 'src="realisation.js?v=1132"')
        html = html.replace('src="period572.js"', 'src="period572.js?v=1132"')
        html = html.replace("</head>", f'<meta name="atlas-archive" content="{base}"></head>', 1)
    return html.encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    files = plan()
    base = archive_base()
    pages = {p: web_html(ROOT / p, base) for p in files if p.suffix == ".html"}
    size = sum(len(pages[p]) if p in pages else (ROOT / p).stat().st_size for p in files)
    print(f"Web edition includes {len(files):,} files and {size:,} bytes")
    if size >= 1_000_000_000:
        raise ValueError("The staged site exceeds the Pages size budget")
    dest = args.destination.resolve()
    dest.mkdir()
    for path in sorted(files):
        src, out = ROOT / path, dest / path
        if src.is_symlink() or not src.is_file():
            raise ValueError(f"Expected a regular file at {path}")
        out.parent.mkdir(parents=True, exist_ok=True)
        if path in pages:
            out.write_bytes(pages[path])
        else:
            shutil.copyfile(src, out)


if __name__ == "__main__":
    main()
