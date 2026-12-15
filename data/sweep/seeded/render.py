import json
from family import templates
from pathlib import Path

source = Path("explorer.in").read_text()
data = json.dumps(templates(), separators=(",", ":"))
Path("explorer.html").write_text(
    source.replace("__FAMILY__", data).replace(
        "__GRAPH__", Path("graph.json").read_text().strip()
    )
)
