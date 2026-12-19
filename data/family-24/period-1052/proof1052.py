"""Generate one unwrapped replay per order and transfer to its short witness."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import csv,sys,subprocess,os
import small,compact

def label(r):
    if r["source"].startswith("index"):return "Case"+str(r["parent"])+"x"+r["source"][5:]
    if r["source"]=="tree16":return "Via"+str(r["order"])
    if r['source']=='shared16':return 'Plus'+str(r['parent'])
    return 'Ref14x'+str(int(r['order'])).zfill(3)
def script(r):
    name=label(r)
    m=int(r['n'])-2
    B=int(r['threshold']);T=int(r['time']);w=r['rule']
    s=(w*B)[:B]+'L'
    _,_,_,_,o,_=small.datum(s,T)
    x,y,b,h=compact.bounds(s,T)
    old,txt=small.script(dict(r,rule=s))
    body=txt.split('theorem traversal')[0].replace(old,name)
    body=body.replace('import TurmiteLean.CarrierJoin','import CheckPrefix')
    idx=[i for i,u in enumerate(w)if u=='R']
    return name,body+f'''open Reachability Balance

theorem mass : Balance.test ⟨{x},{y},{b},{h}⟩ {B} {o} {T}
    (Carrier.stop {B+1} schedule grid{name}) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p {T} ≤ {B} :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split {T} frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal {len(w)-1} {idx}

theorem transferred : RawEntry witness split {T} frame ∧ Lift.Compatible {m} witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split {T} frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness {T} (Lift.period {m}) = turns split :=
  Lift.order (m:={m}) (d:=split) (F:=frame) (w:=witness) (T:={T}) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness ({T}+i)) {r['period']} ({r['dx']},{r['dy']}) :=
  Lift.carried (m:={m}) (d:=split) (F:=frame) (w:=witness) (T:={T}) transferred.1.lift transferred.2

theorem every (M : Nat) (h : {B} ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split {T} frame ∧
      Highway (fun i => orbit v ({T}+i)) (Lift.period {m}) (twice frame.unit) :=
  Completion.every (B:={B}) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end {name}
'''
def build(job):
    name,s=job
    src=Path(name+'.lean');log=src.with_suffix('.log');obj=src.with_suffix('.olean')
    if log.exists() and obj.exists() and src.read_text()==s and log.read_text().count('depends on axioms')==5:return
    src.write_text(s)
    with log.open('w')as f:
        subprocess.run([lean,'-s','196608',src,'-o',obj],stdout=f,stderr=subprocess.STDOUT,env=env,check=True)
    z=log.read_text()
    assert 'sorry' not in z and 'error:'not in z and z.count('depends on axioms')==5
    print(name,flush=True)
if __name__=='__main__':
    assert __debug__
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()+os.pathsep+os.getcwd())
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    seen=set()
    with ThreadPoolExecutor(int(sys.argv[1]))as pool:
        for file in sys.argv[2:]:
            with open(file)as f:jobs=[script(r)for r in csv.DictReader(f)]
            assert len({m for m,s in jobs}-seen)==len(jobs)
            seen.update(m for m,s in jobs)
            list(pool.map(build,jobs))
