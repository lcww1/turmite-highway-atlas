"""Run leanchecker in fresh processes on the requested certificate modules."""
from pathlib import Path
import os,subprocess,sys

if __name__=="__main__":
    assert __debug__
    path=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip()
    env=dict(os.environ,LEAN_NUM_THREADS=sys.argv[2],LEAN_PATH=path+os.pathsep+os.getcwd())
    checker=subprocess.check_output(["lake","env","which","leanchecker"],text=True).strip()
    names=Path(sys.argv[1]).read_text().split()
    assert names and len(names)==len(set(names))
    for j in range(0,len(names),10):
        batch=names[j:j+10]
        for name in batch:assert Path(name+".olean").is_file()
        p=subprocess.run([checker,"--verbose",*batch],env=env,capture_output=True,text=True)
        if p.returncode:raise RuntimeError(p.stdout+p.stderr)
        assert set(p.stdout.splitlines())=={"replaying "+m for m in batch}
        print(p.stdout,end="",flush=True)
