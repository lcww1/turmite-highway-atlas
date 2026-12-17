"""Replay every failed dense-grid boundary case on an independent sparse plane."""
import hashlib,subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import summarise

def run(raw,workers):
    src=Path(__file__).resolve().parent
    for n in (5,6,7):
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",src/"edge.cpp","-o",raw/f"sparse{n}"],check=True)
    results=[]
    for row in summarise.read(raw/"screen.csv"):
        folder=raw/row["name"]
        n=row["n"]
        es=[l for f in sorted(folder.glob("*.txt"),key=lambda p:int(p.stem))
            for l in f.read_text().splitlines() if l.startswith("edge ")]
        assert len(es)==int(row["edge_exits"])
        assert hashlib.sha256("".join(x+"\n" for x in es).encode()).hexdigest()==row["edge_hash"]
        words=[x.split()[1] for x in es]
        assert len(set(words))==len(words)
        def test(part):
            p=subprocess.run([raw/f"sparse{n}",src/f"targets{n}.txt",row["clocks"]],capture_output=True,
                             check=True,input="".join(w+"\n" for w in part),text=True)
            assert p.stderr.strip()==f"tested {len(part)}"
            if p.stdout:print(p.stdout,flush=True)
            return p.stdout
        with ThreadPoolExecutor(workers)as pool:
            extra="".join(pool.map(test,[words[j:j+32] for j in range(0,len(words),32)]))
        info=dict(name=row["name"],replayed=len(words),extra=len(extra.splitlines()),edge_hash=row["edge_hash"])
        print(row["name"],len(words),info["extra"],flush=True)
        results.append(info)
        if extra:(folder/"recovered.out").write_text(extra)
    summarise.write(raw/"boundary.csv",results)
if __name__=="__main__":
    assert __debug__
    run(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
