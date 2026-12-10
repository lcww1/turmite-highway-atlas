"""Check drawings against McNamara's seeds.tsv and Lutfalla's GL_ant v2 ZIP.

Use the two pinned files listed in data/shape-review/search.json. Requires
Python 3 and Node.js. The archive checksum is verified before running its
configuration constructors. All walks use an unbounded square lattice.
"""
import argparse
import csv
import hashlib
import json
import subprocess
import zipfile
from collections import defaultdict
from pathlib import Path

from shape_geometry import edge_pattern, shape_word

ROOT = Path(__file__).resolve().parents[1]


def check_file(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Checksum mismatch for {path}")


def gl_examples(archive):
    with zipfile.ZipFile(archive) as package:
        # Drop the browser-only call that initializes the form.
        code = package.read("js/highway.js").decode().split(" highway_parameters(); // just loading")[0]
    configurations = {
        "classic": ("lr_highway_configuration",104),
        "LLLR-long": ("l3r_longhighway_configuration",156),
        "LLRRRL-horizontal": ("llrrrl_highway_horizontal",300),
    }
    for period in (308,380,384,388,928):
        configurations[f"LLRL-{period}"] = (f"llrl_highway{period}",period)
    for n in range(33):
        for word,fn,base,step in (("LLRLRL","llrlrl_highway_configuration",220,24),
                                  ("LLRRRL","llrrrl_diagonal_configuration",800,96),
                                  ("LLRLRLL","llrlrll_highway_configuration",208,24)):
            configurations[f"{word}/{n}"] = (f"{fn}({n})",base+step*n)
    for k in range(1,17):
        configurations[f"L2kR/{k}/fund"] = (f"l2kr_highway_configuration({k},{k})",16*k+2)
        for i in range(1,k):
            configurations[f"L2kR/{k}/{i}"] = (f"l2kr_highway_configuration({k},{i})",32*k+4)
        for i in range(1,k+1):
            configurations[f"L(2k+1)R/{k}/{i}"] = (f"l2k1r_highway_configuration({k},{i})",32*k+20)
    constructors = ",".join(expr for expr,p in configurations.values())
    prelude = "const int=Number; function make2DArray(n,m){return Array.from({length:n},()=>Array(m).fill(0))}"
    script = f"{prelude}\n{code}\nconsole.log(JSON.stringify([{constructors}]))"
    process = subprocess.run(["node","-"],input=script,text=True,stdout=subprocess.PIPE,check=True)
    for (name,(expr,period)),sample in zip(configurations.items(),json.loads(process.stdout.splitlines()[-1]),strict=True):
        x,y = sample["antposition"]
        word = sample["antword"]
        heading = ("ANTUP","ANTRIGHT","ANTDOWN","ANTLEFT").index(sample["antdir"])
        tape = {(i,j):s for i,col in enumerate(sample["grid"]) for j,s in enumerate(col) if s}
        turns = []
        for _ in range(10*period):
            state = tape.get((x,y),0)
            turn = word[state]
            turns.append(turn)
            tape[x,y] = (state + 1) % len(word)
            heading = (heading + (1 if turn == "R" else -1)) % 4
            x += (0,1,0,-1)[heading]
            y += (-1,0,1,0)[heading]
        cycle = "".join(turns[-period:])
        assert "".join(turns[-5*period:]) == cycle*5, name
        yield name,cycle


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds",type=Path)
    ap.add_argument("gl_ant",type=Path)
    args = ap.parse_args()
    sources = json.loads((ROOT/"data/shape-review/search.json").read_text())["sources"]
    check_file(args.seeds,next(s["sha256"] for s in sources if s["url"].endswith("seeds.tsv")))
    check_file(args.gl_ant,next(s["sha256"] for s in sources if s.get("file") == "gl_ant_v2.zip"))
    footprints = defaultdict(list)
    traversals = {}
    with (ROOT/"data/shape-review/assessments.csv").open() as f:
        for row in csv.DictReader(f):
            word = row["rule"]
            with (ROOT/"data/traces"/(word+".csv")).open() as trace:
                turns = "".join(word[int(t["read"])] for t in csv.DictReader(trace))
            footprints[edge_pattern(turns)].append(word)
            traversals[shape_word(turns)] = word
    with args.seeds.open() as f:
        seeds = [(row["rule"],row["highway_word"]) for row in csv.DictReader(f,delimiter="\t")]
    for source,examples in (("McNamara",seeds),("GL_ant",gl_examples(args.gl_ant))):
        count = 0
        matches = defaultdict(list)
        for name,turns in examples:
            count += 1
            for word in footprints.get(edge_pattern(turns),()):
                matches[word].append({"example":name,"ordered":traversals.get(shape_word(turns)) == word})
        print(json.dumps({"source":source,"examples":count,"matches":matches},sort_keys=True))


if __name__ == "__main__":
    main()
