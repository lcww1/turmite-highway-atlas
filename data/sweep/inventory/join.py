"""Join the dynamic and route-only certificates, comparing every witness."""
from pathlib import Path
from collections import defaultdict,Counter
import sys, csv, statistics
from prepare import read,write
U="LLRLRRLRRRLLLLLLL"
def main(root,work,out):
    giants=[]
    allcases=[]
    for name in ('sixteen','fifteen'):
        folder=out/name
        cases=read(folder/'audit.csv')
        routes=read(folder/'route.csv')
        slots=read(folder/'visits.csv')
        truth={r["rule"]:r for r in read(root/'data'/name/'certificates.csv')}
        assert len(cases)==len(routes)==len(truth)
        seed=defaultdict(dict);common=defaultdict(dict)
        for filename, store, last in [('seeds',seed,'choices'),('common',common,'required_visits')]:
            for r in read(folder/(filename+'.csv')):
                pair=(int(r['x']),int(r['y']))
                assert pair not in store[r['word']]
                store[r['word']][pair]=(int(r['colour']),int(r[last]))
        rebuilt=read(folder/'recovered.csv')
        assert sum(map(len,seed.values()))==len(rebuilt)
        assert {r["word"] for r in rebuilt}==set(truth)
        for r in rebuilt:
            assert seed[r["word"]][int(r["x"]),int(r["y"])]==(int(r["colour"]),int(r["choices"]))
        assert len(set((r["word"],r["x"],r["y"])for r in rebuilt))==len(rebuilt)
        by=defaultdict(dict)
        for r in slots:by[r["word"]][int(r["visits"])]=int(r["site_classes"])
        with (work/(name+'.witnesses')).open('w') as stream:
            for row,b in zip(cases,routes):
                w=row['word'];ref=truth[w]
                for k in row.keys() & b.keys():assert row[k]==b[k],(w,k)
                assert (int(row['period'])==sum(n*v for n,v in by[w].items())
                        and int(row['site_orbits'])==sum(by[w].values()) and int(row['peak_visits'])==max(by[w]))
                assert int(row['turn_min'])==len(seed[w])<=int(row['read_min'])
                assert b["edges_per_repeat"]==ref["edges_per_repeat"]
                merged=dict(row,**{k:v for k,v in b.items() if k not in row})
                allcases.append(merged)
                print(w,row['period'],file=stream)
                def emit(assignment):
                    print(row["turn_phase"],row["norm_dx"],row["norm_dy"],len(assignment),file=stream)
                    for (x,y),(c,k) in sorted(assignment.items()):print(x,y,c,k,file=stream)
                emit(seed[w])
                if w in (U[:15],U[:16]):
                    assert seed[w].keys()==common[w].keys()
                    assert max(by[w])==17
                    assert all(0<c<15 and 0<k<=17-c for c,k in common[w].values())
                    emit(common[w])
                    write(out/f'seed-{len(w)}.csv', [dict(x=x,y=y,colour=c,remaining_visits=k)
                          for (x,y),(c,k) in sorted(common[w].items())])
                    giants.append(merged)
        print(name, "all dual certificates and witness files agree",len(cases))
        for k in ('turn_initial','turn_min','read_min','peak_visits'):
            values=[int(r[k]) for r in cases]
            print(k,'min median max total',min(values),statistics.median(values),max(values),sum(values))
        print("Strict phase saving",sum(r["turn_initial"]!=r["turn_min"] for r in cases))
        print("Strict turn/read saving",sum(r["turn_min"]!=r["read_min"] for r in cases))
        print("Total ray points",sum(int(r["ray_checks"]) for r in cases))
        print("Blank steps",sum(int(r["period"])+int(r["full"]) for r in cases))
        print("Delays at least a period",Counter(r["group"] for r in cases if int(r["full"])-int(r["path"])>=int(r["period"])))
        print("Fewest seeds",[(r["word"],r["period"],r["turn_phase"]) for r in cases if r["turn_min"]=="2"][:8])
    write(out/'giants.csv',giants)
    write(out/'minima.csv',allcases)
    fact=[(i,U[:i])for i in range(1,len(U)+1)if (U[:i]*17)[:17]==U]
    assert [i for i,_ in fact]==[15,16,17]
    print("Shortest cyclic words carrying the common prefix",fact)
if __name__=='__main__':
    assert __debug__
    main(*map(Path,sys.argv[1:]))
