"""Read the physical periods too large for individual CSV cards."""
from hashlib import sha256
from pathlib import Path
import json
import zipfile

DATA = Path(__file__).resolve().parents[1]/"data"
LONG = {r["rule"]:dict(r, sheet=sheet) for sheet in ("fifteen","sixteen")
        for r in json.loads((DATA/sheet/"long.json").read_text())}


def trace_link(word):
    if word in LONG:
        return "data/"+LONG[word]["sheet"]+"/evidence.zip", "Compact trace and pose (ZIP)"
    return "data/traces/"+word+".csv", "Representative period trace"


def compact(word, target=None):
    a = LONG[word]
    p = a["period"]
    with zipfile.ZipFile(DATA/a["sheet"]/"evidence.zip") as archive:
        header = archive.read(word+"/meta.txt")
        reads = archive.read(word+"/reads.bin")
    fields = header.decode().split()
    assert fields[0]==word
    assert list(map(int,fields[1:8]))==[a[k] for k in ("period","dx","dy","path","pose","full","certified_from")]
    assert len(reads)==p+1+a["full"]-a["path"] and max(reads)<len(word)
    assert sha256(reads).hexdigest()==a["window_sha256"]
    assert sha256(reads[-p:]).hexdigest()==a["trace_sha256"]
    if target:
        (target/"meta.txt").write_bytes(header)
        (target/"reads.bin").write_bytes(reads)
    return tuple(map(int,fields[11:14]))
