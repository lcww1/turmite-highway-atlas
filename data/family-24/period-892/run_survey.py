from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,sys
def survey(name):
    with (root/(name+'.survey')).open('w') as f:
        p=subprocess.Popen([root/'survey12'],text=True,stdin=subprocess.PIPE,stdout=f)
        count=0
        for path in [root/(name+'.log'),root/name/'checked.out']:
            if path.exists():
                for s in path.open():
                    if s.startswith('hit '):p.stdin.write('12 '+s[4:]);count+=1
        p.stdin.close()
        assert p.wait()==0
    print(name,count,flush=True)
if __name__=='__main__':
 root=Path(sys.argv[1])
 with ThreadPoolExecutor(5)as pool:list(pool.map(survey,sys.argv[2:]))
