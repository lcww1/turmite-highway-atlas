from ledger import *
def nearby(raw,dest,name='nearby'):
    seen=set();profiles=Counter();examples={}
    for s in (raw/(name+'.survey')).open():
        n,w,t,j,x,y,h,p,*fields=s.split()
        assert int(n)==9
        key=(t,j,x,y,h,cycle(w,int(p)))
        if key in seen:continue
        seen.add(key)
        q=tuple(map(int,fields));profiles[q]+=1
        examples.setdefault(q,dict(rule=w,time=t,index=j,x=x,y=y,heading=h,rank_count=p))
    printed=sum(1 for s in data(raw,name))
    tot=[list(map(int,f.read_text().split()[2:5])) for f in (raw/name).glob('*.sum')]
    a,b,c=map(sum,zip(*tot))
    assert a==dict(nearby=1179655,touch=884736)[name] and b==printed and c==0
    labels=[k+z for k in 'FG'for z in ('','pre','east','south','sr','nr')]
    write(dest/(name+'_profiles.csv'),[dict(zip(labels,q,strict=True),histories=profiles[q],**examples[q],inputs=a,hits=b)for q in sorted(profiles)])
    print(a,b,len(seen),profiles)
if __name__=='__main__':
    for name in ('nearby','touch'):nearby(*map(Path,sys.argv[1:]),name)
