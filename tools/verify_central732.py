"""Check the second period-732 release against the frozen first one."""
import argparse,sys,tempfile,subprocess
from pathlib import Path
import verify_period732 as old
from verify_period732 import (read_rows,split,strings,name,proof492,approach,boundary,collar,
    target,targets,record,replay,window,SID,exceptional,primitive)
BASE=old.BASE.parent/'central-732'
sys.path.insert(0,str(BASE))
import combine10,free10,widths,repeat

def rows(file):return read_rows(BASE/(file+'.csv'))
def typed(r):return {k:v if k in ('rule','source','shape_id','traversal_id')else int(v)for k,v in r.items()}
def check_module(mod,s=None):
    src=(BASE/(mod+'.lean')).read_text()
    assert not any(x in src for x in ('sorry','admit','axiom ','native_decide'))
    if s is not None:assert src==s
    note=' '.join((BASE/(mod+'.txt')).read_text().split())
    assert 'error:' not in note and 'sorry' not in note
    assert note.count('depends on axioms')==src.count('#print axioms')>0
    for item in note.split('depends on axioms: ')[1:]:
        assert item.startswith(('[propext, Classical.choice, Quot.sound]','[propext, Quot.sound]'))

def exterior():
    # Inspect every K departure before H on the additional period-652 orbit.
    r=typed(rows('east9')[0])
    assert r['c']==0
    dx,dy=target.D[r['heading']]
    x,y=r['x'],r['y']
    p=(-dx*x-dy*y,dy*x-dx*y,(1-r['heading'])%4)
    g={};events=[]
    for t in range(r['time']-87):
        j=g.get(p[:2],0)
        a=r['rule'][j%r['length']]
        if p[:2]==(2,-4):
            events.append(dict(clock=t,rank=j,incoming='NESW'[p[2]],turn=a,
                outgoing='NESW'[boundary.turn(p,a)[2]]))
        g[p[:2]]=j+1
        p=boundary.turn(p,a)
    assert p==(2,-3,0) and len(events)==22
    assert sum(q['incoming']=='W'for q in events[:7])==6
    assert sum(q['outgoing']=='N'for q in events)==7
    assert [strings(q) for q in events]==rows('east_steps')
    for file,n,expected in [('profiles',10,635367),('nearby_profiles',9,75276),('touch_profiles',9,93898)]:
        data=rows(file)
        assert sum(int(q['histories'])for q in data)==expected
        for q in data:
            d=targets.splits(n)[int(q['index'])]
            case=dict(q,n=n,order=0,a=d[0],b=d[1],c=d[2])
            z=collar.profile(case)
            assert int(q['G'])==n-1
            assert all(str(z[k])==q[k] for k in q if k.startswith(('F','G')))
    print('Exterior profiles and first visits to K agree.')

def verify(blank,raw):
    assert __debug__
    prior=read_rows(old.BASE/'fixed10.csv')
    fixed=rows('fixed10');bound=rows('bounds')
    fresh=rows('witnesses')
    cases=rows('extra75')+rows('east9')+fresh
    assert len(prior)==165 and len(fresh)==24
    assert fixed==sorted(prior+fresh,key=lambda q:int(q['order']))
    assert [int(r['order']) for r in fixed]==list(range(189))
    assert len({q['traversal_id']for q in fixed})==189
    assert sum(len(q['rule'])==88 for q in fixed)==172
    assert all(int(r['order'])%9 in (3,4,5)for r in fresh)
    assert [strings(q)for q in widths.widths(BASE)]==rows('lengths')
    data=rows('lengths')
    assert max(int(r['earliest_contiguous']) for r in data)==173
    assert not any(all(k>=int(r['earliest_contiguous'])or str(k) in r['isolated'].split()for r in data)for k in range(1,173))
    modules={'Frontier','GateEast','Direct10','Tails10'}
    check_module('Direct10',combine10.assemble(BASE,10))
    check_module('Tails10',free10.build(BASE))
    for mod in ['Frontier','GateEast']:check_module(mod)
    for i,(q,b,r)in enumerate(zip(fixed,bound,rows('orders'),strict=True)):
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert r['blank']=='proved' and int(r['order'])==i and split(r)==targets.splits(10)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(10,split(r))
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        for d in (split(r),target.flip(10,split(r))):
            assert target.lookup(10,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {173,174,185,*target.direct_lengths(10,d)}:
                s,t,phase=target.lookup(10,d,k)
                w=target.extend(s,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==data[i]['prefix']
        if q in fresh:
            m,s=proof492.uniform(b);check_module(m,s);modules.add(m)
    for q in cases:
        m,s=proof492.blank(q);check_module(m,s);modules.add(m)
        z=typed(q);n=z['n'];w=z['rule'];t=z['time'];d=split(z)
        j=targets.splits(n).index(d)
        assert z['order']==min(j,len(targets.splits(n))-1-j)
        assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
        assert z['shape_id']==SID and z['period']==80*n-68
        folder=BASE/m
        tr,u=record(z,folder/'trace.csv')
        assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    for group,key in [(fresh,''),(rows('east9'),'east_')]:
        assert [strings(z)for q in group for z in approach.check_case(q)]==rows(key+'gates')
        assert [strings(boundary.observe(q))for q in group]==rows(key+'visits')
        assert [strings(collar.profile(q))for q in group]==rows(key+'collar')
    extra=rows('extra75')[0]
    assert extra['rule']==target.lookup(10,split(fixed[75]),173)[0]
    assert extra['traversal_id']==fixed[75]['traversal_id']
    for r,q in zip(rows('sources'),sorted(fresh,key=lambda q:int(q['order'])),strict=True):
        assert r['rule']==q['rule'] and r['order']==q['order']
        assert target.cycle(r['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    assert len(modules)==54 and sorted(modules)==(BASE/'modules.txt').read_text().splitlines()
    assert sorted('replaying '+m for m in modules)==sorted((BASE/'kernel.txt').read_text().splitlines())
    exterior()
    if blank:
        with tempfile.TemporaryDirectory()as scratch:
            tmp=Path(scratch)
            old.independent(tmp,[typed(q) for q in cases],BASE)
    if raw:
        with tempfile.TemporaryDirectory()as scratch:repeat.check(Path(raw),Path(scratch))
    print('189 orders, 26 new blank certificates, 54 new Lean modules. All checks passed.')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--blank',action='store_true')
    p.add_argument('--raw')
    args=p.parse_args()
    verify(args.blank,args.raw)
