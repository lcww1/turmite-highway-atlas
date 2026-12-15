"""Count directly replayable ordered routes, identifying exact cyclic turns."""
from collections import Counter,defaultdict
from pathlib import Path
import sys
from prepare import read,write
from bands import A,B,U

def pref(w,n):return (w*((n+len(w)-1)//len(w)))[:n]
def index(work,out,keys):
    rows=[]
    for key in keys:
        if key=='wider':
            for r,a in zip(read(out/'wider/route.csv'),read(out/'wider/input.csv'),strict=True):
                assert all(a[k]==r[k]for k in r.keys() & a.keys())
                rows.append(dict(r,**a))
        else:
            rows.extend(read(out/('extension'if key=='seventeen'else key)/'audit.csv'))
    tag=out/('expanded' if 'wider'in keys else 'sample')
    tag.mkdir(exist_ok=True)
    by={r['word']:r for r in rows}
    grouped=Counter(r['period']for r in rows)
    classes=defaultdict(list)
    for key in keys:
        with (work/(key+'.bin')).open('rb') as stream:
            for line in (work/(key+'.in')).read_text().splitlines():
                w,p,*_=line.split()
                assert by[w]['period']==p
                orbit=classes[p]
                turn=None
                if grouped[p]==1:
                    stream.seek(int(p),1)
                else:
                    raw=stream.read(int(p))
                    assert len(raw)==int(p)and max(raw)<len(w)
                    turn=raw.translate(w.encode()+bytes(256-len(w)))
                    same=next((members for turns,members in orbit if turn in turns),None)
                    if same is not None:
                        same.append(w)
                        continue
                orbit.append((turn*2 if turn is not None else b'',[w]))
    families=[]
    routes=defaultdict(list)
    reps={}
    for p,group in classes.items():
        for turns,words in group:
            rep=min(words,key=lambda w:(len(w),w))
            row=by[rep]
            k=int(row['peak_visits'])
            s=pref(rep,k)
            for w in words:
                assert pref(w,k)==s
                for key in ['turn_min','turn_max','peak_visits','period','site_orbits']:
                    assert row[key]==by[w][key],(key,w,rep)
                reps[w]=rep
            routes[s].append(rep)
            families.append(dict(representative=rep,period=p,min_seed=row['turn_min'],copies=len(words),
                                 K=k,required_prefix=s,blank_rules=' '.join(sorted(words))))
    assert len(reps)==len(rows)
    write(tag/'routes.csv',sorted(families,key=lambda r:r['representative']))
    def admitted(s):
        return sorted((r for i in range(1,len(s)+1)for r in routes.get(s[:i],())),key=lambda w:(int(by[w]['period']),w))
    carriers=[]
    kmax=max(map(len,routes))
    for w in sorted(by):
        enabled=admitted(pref(w,kmax))
        assert reps[w]in enabled
        carriers.append(dict(rule=w,source=reps[w],count=len(enabled),ordered_routes=' '.join(enabled)))
        if w in (A,B,U):
            assert enabled==([z for z in (B,A,U) if z in by and (z!=U or w==U)])
    write(tag/'carriers.csv',carriers)
    # A longest matching required prefix realises the whole compatible chain.
    champion=max(len(admitted(s))for s in routes)
    best=[s for s in routes if len(admitted(s))==champion]
    print(len(rows),'reports;',len(families),'ordered routes;',len(routes),'different required prefixes')
    print('Carriers by number of ordered routes',sorted(Counter(r['count']for r in carriers).items()))
    print('Multiple ordered routes',sum(r['count']>1 for r in carriers))
    print('Maximum for any word',champion,'from',len(best),'prefix(es)',best[:2])
    print('Most periods for one carrier',max(len({by[z]['period']for z in admitted(s)})for s in routes))
    clock_limit=max(len({by[z]['period']for z in admitted(s)})for s in routes)
    winners=[s for s in routes if len({by[z]['period']for z in admitted(s)})==clock_limit]
    print('Most distinct periods achieved at',winners[:3])
    print('Totals per length')
    for n in (15,16,17):print(n,sorted(Counter(r['count']for r in carriers if len(r['rule'])==n).items()))
    if len(keys)==3 and 'seventeen'in keys or len(keys)==4:
        write(tag/'most-periods.csv',[dict(prefix=s,count=clock_limit,routes=' '.join(admitted(s)),periods=' '.join(sorted({by[z]['period']for z in admitted(s)},key=int)))for s in sorted(winners)])
    write(tag/'maximum.csv' ,[dict(prefix=s,count=champion,routes=' '.join(admitted(s)),periods=' '.join(by[z]['period']for z in admitted(s)))for s in sorted(best)])
    return dict(rules=len(rows),ordered_routes=len(families),prefixes=len(routes),multiple=sum(r['count']>1 for r in carriers),max_orders=champion,max_periods=clock_limit,maximum_prefix=' '.join(best))
if __name__=='__main__':
    assert __debug__
    work,out=map(Path,sys.argv[1:])
    categories=dict(sixteen=['sixteen'],fifteen=['fifteen'],combined=['fifteen','sixteen'],sample=['fifteen','sixteen','seventeen'],through16=['fifteen','sixteen','wider'],expanded=['fifteen','sixteen','wider','seventeen'])
    write(out/'counts.csv',[dict(scope=k,**index(work,out,v))for k,v in categories.items()])

