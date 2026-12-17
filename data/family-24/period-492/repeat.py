"""Repeat the optional discovery screens in a fresh directory. Run from scratch."""
import subprocess,sys
from pathlib import Path
import summarise

src=Path(__file__).resolve().parent

def repeat(folder,workers):
    folder.mkdir()
    for n in (5,6,7):
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",src/"hunt.cpp",
                        "-o",folder/f"hunt{n}"],check=True)
    plans=summarise.read(src/"plans.csv")
    for p in plans:
        n=p["n"]
        fields=["n","min_letters","max_letters"] if p["mode"]=="scan" else [
            "n","min_letters","min_rights","max_rights","first_index","stop_index"]
        cmd=[sys.executable,"-B",src/(p["mode"]+".py"),folder/f"hunt{n}",src/f"targets{n}.txt",
             folder/p["name"],p["clocks"],workers,*[p[k] for k in fields]]
        with (folder/(p["name"]+".log")).open("x") as log:
            subprocess.run(cmd,stdout=log,check=True)
    summarise.condense(folder,plans)
    for name in ("screen.csv","proposals.csv"):
        assert (folder/name).read_bytes()==(src/name).read_bytes()

if __name__=="__main__":
    assert __debug__
    repeat(Path(sys.argv[1]).resolve(),sys.argv[2])
