import csv,subprocess,sys,itertools,concurrent.futures
from pathlib import Path
def census(base,depth,jobs):
 def run(q):
    s=base+''.join(q)
    p=subprocess.check_output(['work/tree15','targets15.txt','600000',str(depth-8)],input=s+'\n',text=True)
    *hits,r=p.splitlines()
    _,w,n,a,b,c,t,m=r.split()
    assert w==s and int(n)==2*(int(a)+int(b)+int(c))-1
    return [''.join(q),n,a,b,c,t,m],hits
 with open(f'work/depth{depth}.csv','x')as f,open(f'work/hits{depth}.txt','x')as g,concurrent.futures.ThreadPoolExecutor(jobs)as e:
    c=csv.writer(f,lineterminator='\n')
    c.writerow(['added','nodes','exhausted','deadline','hits','last','steps'])
    for row,hits in e.map(run,itertools.product('LR',repeat=8)):
        c.writerow(row);f.flush()
        for h in hits:print(h,file=g,flush=True)
if __name__=='__main__':census(Path('work/p15').read_text().strip(),int(sys.argv[1]),int(sys.argv[2]))
