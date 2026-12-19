from pathlib import Path
import concurrent.futures as cf,itertools,csv,sys,subprocess
def search(size,d,jobs,t=600000):
 root=Path(f'work/p{size}n').read_text().strip()
 def one(bits):
    word=root+''.join(bits)
    p=subprocess.check_output(['work/tree19','targets19.txt',str(t),str(d-7)],text=True,input=word+'\n')
    *hits,r=p.splitlines()
    _,w,n,a,b,c,k,m=r.split()
    assert w==word and int(n)==2*(int(a)+int(b)+int(c))-1
    return [''.join(bits),n,a,b,c,k,m],hits
 name=f'work/u{size}d{d}'
 with open(name+'.csv','x')as f,open(name+'.txt','x')as g,cf.ThreadPoolExecutor(jobs)as e:
    c=csv.writer(f,lineterminator='\n')
    c.writerow(['added','nodes','exhausted','deadline','hits','last','steps'])
    for row,hits in e.map(one,itertools.product('LR',repeat=7)):
        c.writerow(row);f.flush()
        for z in hits:
            print(z,file=g,flush=True)
            if z.startswith("hit"):print(size,len(z.split()[1])-len(root),z.split()[1][len(root):],z.split()[2:],flush=True)
if __name__=='__main__':search(sys.argv[1],*map(int,sys.argv[2:]))
