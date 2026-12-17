"""Build fixed-word and uniform length certificates from the published data."""
from pathlib import Path
import sys,os,subprocess,csv
from concurrent.futures import ThreadPoolExecutor
import small,compact
def blank(r):
    name,s=small.script(r)
    s='import TurmiteLean.Completion\n'+s
    s=s.replace('#print axioms entered','''theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split '''+str(r['certified_from'])+''' frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered''')
    return name,s
def uniform(r):
    old,s=compact.script(r)
    name='Bound'+str(r['order']).zfill(2)
    return name,s.replace(old,name)
def run(job):
    name,s=job
    src=Path(name+'.lean')
    obj=src.with_suffix('.olean')
    log=src.with_suffix('.log')
    count=5 if name.startswith("Small") else 2
    if obj.exists() and src.read_text()==s and log.exists() and log.read_text().count("depends on axioms")==count and 'error:' not in log.read_text():return
    src.write_text(s)
    with log.open('w') as f:
        subprocess.run([lean,'-s','131072',src,'-o',obj],env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    result=log.read_text()
    assert result.count("depends on axioms")==count and "sorry" not in result and "error:" not in result
    print(name,'verified',flush=True)

if __name__=='__main__':
    assert __debug__
    src=Path(sys.argv[1])
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()+os.pathsep+os.getcwd())
    with ThreadPoolExecutor(int(sys.argv[2])) as pool:
        for file in sys.argv[3:] or ['witnesses.csv','bounds.csv']:
            gen=uniform if file=='bounds.csv' else blank
            jobs=[gen(r) for r in small.rows(src,file)]
            assert len(set(name for name,s in jobs))==len(jobs)
            for _ in pool.map(run,jobs):pass
