"""Crosswalk the planned inventory and extract physical reads for a separate replay."""
import csv, io, zipfile, sys
from collections import defaultdict, Counter
from pathlib import Path
from hashlib import sha256

def read(file):
    with file.open() as f: return list(csv.DictReader(f))
def digest(raw): return sha256(raw).hexdigest()
def write(file, records):
    with file.open("w",newline="") as f:
        wr=csv.DictWriter(f,fieldnames=records[0].keys(),lineterminator="\n")
        wr.writeheader()
        wr.writerows(records)

def main(snap, plan, scratch, output):
    data=snap/'data'
    scratch.mkdir(exist_ok=True)
    output.mkdir(exist_ok=True)
    proposal={r['rule']:r for r in read(plan/'16-letter-reports.csv')}
    pilot={r['rule'] for r in read(plan/'16-letter-pilot.csv')}
    assert len(proposal)==2219 and len(pilot)==36
    evidence=data/'coverage/evidence'
    descriptors={r['id']:r for r in read(evidence/'descriptors.csv')}
    maps={r['number']:r for r in read(evidence/'assignments.csv')}
    cells={r['rule']:r for r in read(data/'coverage/rules.csv')}
    assert len(cells)==65535 and Counter(r['status'] for r in cells.values())==dict(atlas=3735,external=309,replay=4405,repetition=26,excluded=3740,finite=53320)
    check=[]
    for n in [16,15]:
        sheet=data/('sixteen' if n==16 else 'fifteen')
        records=read(sheet/'certificates.csv')
        assert len({r['rule'] for r in records})==len(records)==(2219 if n==16 else 1174)
        if n==16:
            assert set(proposal)=={r['rule'] for r in records}
        groups=defaultdict(list)
        for i,r in enumerate(records,2):
            w=r["rule"]
            assert len(w)==n and w[0]=="L"
            c=cells[w]
            assert c["replay_ref"]==f"{sheet.name}/certificates.csv:{i}"
            assert c["status"] in ("atlas","replay") and c["volunteer_id"]==r["highway_id"]
            assert all(c[k]==r[k] for k in ("period","dx","dy"))
            v=descriptors[r["highway_id"]]
            assert v['period']==r['period'] and r['winding']==v['winding']
            assert sorted([abs(int(r["dx"])),abs(int(r["dy"]))])==[int(v['minor']),int(v['major'])]
            assert all(maps[r['number']][stage]==r["highway_id"] for stage in ("june_2023","september_2026","november_2026"))
            word="".join("R" if int(r["number"])&(1<<j) else "L" for j in range(n))
            assert word==r["numbered_word"] and len(bin(int(r["number"])))-2==n
            literal=word[0]=='L'
            assert w==(word if literal else word.translate(str.maketrans("RL","LR")))
            kind=('axial' if int(v['minor'])==0 else 'diagonal' if v['major']==v['minor'] else 'oblique')+('-literal' if literal else '-mirror')
            assert kind==r['stratum']
            groups[kind].append(r)
            if n==16:
                assert all(proposal[w][k]==r[k] for k in ("number","numbered_word","highway_id","stratum"))
                assert proposal[w]['absolute_major']==v['major'] and proposal[w]['absolute_minor']==v['minor']
                assert proposal[w]['reported_period']==r['period']
        for group,rows in sorted(groups.items()):
            chosen={j*(len(rows)-1)//5 for j in range(6)}
            for j,r in enumerate(sorted(rows,key=lambda a:(int(a['period']),int(a['number'])))):
                w=r['rule']
                assert (r['group']=='pilot')==(j in chosen)
                if n==16:
                    assert (w in pilot)==(j in chosen)==(proposal[w]['stage']=='pilot')
                    assert int(proposal[w]['rank_zero_based'])==j
                check.append(dict(rule=w,stratum=group,rank=j,stage=r['group'],number=int(r['number']),period=int(r['period']),coverage=cells[w]['status']))
        archive=sheet/'evidence.zip'
        with zipfile.ZipFile(archive) as z, (scratch/(sheet.name+'.in')).open('w') as inp,(scratch/(sheet.name+'.bin')).open('wb') as raw:
            for r in sorted(records,key=lambda r:(r["group"]!="pilot",-int(r["period"]),int(r["number"]))):
                w=r['rule']
                if int(r["period"])>100000:
                    payload=z.read(w+'/reads.bin')
                    assert digest(payload)==r["window_sha256"]
                    rawreads=payload[-int(r["period"]):]
                    assert digest(rawreads)==r["trace_sha256"]
                else:
                    payload=z.read(w+'/trace.csv')
                    assert digest(payload)==r["trace_sha256"]
                    rawreads=bytes(int(line.split(b',')[-1]) for line in payload.splitlines()[1:])
                assert len(rawreads)==int(r['period'])
                print(*(r[k] for k in ('rule','period','dx','dy','path','pose','full','number','winding','group')),file=inp)
                raw.write(rawreads)
        print(n,len(records),'pilot',sum(r["group"]=="pilot" for r in records),'verified input reads', (scratch/(sheet.name+'.bin')).stat().st_size)
    write(output/"crosswalk.csv",check)

if __name__=="__main__":
    assert __debug__
    main(*map(Path,sys.argv[1:]))
