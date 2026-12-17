"""Repeat the optional discovery screens in a fresh directory. Run from scratch."""
import subprocess,sys
from pathlib import Path
import summarise

src=Path(__file__).resolve().parent

def repeat(folder,workers):
    folder.mkdir()
    for runner,n in [("quick",8),("hunt",8),("paired",8),("paired",6)]:
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}","-DLANES="+("8" if runner=="paired" else "6"),
                        src/(runner+".cpp"),"-o",folder/f"{runner}{n}"],check=True)
    plans=summarise.read(src/"plans.csv")
    for p in plans:
        n=p["n"]
        runner={"pilot":"hunt","light":"quick","heavy":"quick"}.get(p["name"],"paired")
        fields=["n","min_letters","max_letters"] if p["mode"]=="scan" else [
            "n","min_letters","min_rights","max_rights","first_index","stop_index"]
        cmd=[sys.executable,"-B",src/(p["mode"]+".py"),folder/f"{runner}{n}",src/f"targets{n}.txt",
             folder/p["name"],p["clocks"],workers,*[p[k] for k in fields]]
        with (folder/(p["name"]+".log")).open("x") as log:
            subprocess.run(cmd,stdout=log,check=True)
    summarise.condense(folder,plans)
    for name in ("screen.csv","proposals.csv"):
        assert (folder/name).read_bytes()==(src/name).read_bytes()

if __name__=="__main__":
    assert __debug__
    repeat(Path(sys.argv[1]).resolve(),sys.argv[2])
