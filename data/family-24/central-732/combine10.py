"""Generate a Lean case reduction for each complete set of split representatives."""
from pathlib import Path
import csv,sys

def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))

def assemble(src,n):
    fixed=read(src/f"fixed{n}.csv")
    caps=read(src/"bounds.csv") if n==10 else []
    m=n-2
    num=(n-4)*(n-3)*(n-1)//2
    assert [int(r['order']) for r in fixed]==list(range(num))
    assert all(int(r['n'])==n and int(r['period'])==80*n-68 for r in fixed)
    lengths=[int(r['length']) for r in fixed]
    length=min(lengths)
    mixed=max(lengths)>length
    formula=""
    if mixed:
        formula=f"def direct (d : Second.Split {m}) : Nat :=\n"
        for k,v in enumerate(lengths):
            if v==length:continue
            q,c=divmod(k,n-1)
            a,b=divmod(q,n-3)
            cond=f"(d.a={a} ∧ d.b={b} ∧ d.c={c}) ∨ (d.a={n-5-a} ∧ d.b={n-4-b} ∧ d.c={n-2-c})"
            formula+=f"  if {cond} then {v} else\n"
        formula+=f"  {length}\n"
    if caps:assert [int(r['order'])for r in caps]==list(range(num))
    labels=[f"Bound{i:02}" for i in range(len(caps))]
    size="M = direct d" if mixed else f"M = {length}"
    if caps:size+=" ∨ 173 ≤ M"
    words=['Small'+r['length']+'x'+r['path'] for r in fixed]
    s='import OneGate\nimport Small173x49881\n'+''.join('import '+w+'\n' for w in words+labels)+f"""
/-! All {num} orders at reference length {n}, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Direct{n}

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

{formula}def HasOrder (d : Second.Split {m}) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) {80*n-68} (twice F.unit)

theorem useOrder {{d e : Second.Split {m}}} {{M T : Nat}} {{F : Frame}}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period {m}) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩
"""
    for k,w in enumerate(words):
        change=(f"have eq : direct d = {lengths[k]} := by rcases h with rfl | rfl <;> rfl\n    rw [eq]\n    " if mixed else "")
        q,c=divmod(k,n-1)
        a,b=divmod(q,n-3)
        s+=f"""
def rep{k} : Second.Split {m} := ⟨{a},{b},{c},{n-5-a},{n-4-b},{n-2-c},rfl,rfl,rfl⟩

theorem cover{k} (d : Second.Split {m}) (h : d = rep{k} ∨ d = rep{k}.flip)
    (M : Nat) (size : {size}) : HasOrder d M := by
  {"rcases size with rfl | le" if caps else "subst M"}
  · {change}refine useOrder (e:={w}.split) (F:={w}.frame) (T:={fixed[k]['time']}) ?_
      ⟨{w}.rule, rfl, {w}.primitive, {w}.aligned, {w}.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
"""
        if k==75:
            s+="""  · by_cases last : M = 173
    · subst M
      refine useOrder (e:=Small173x49881.split) (F:=Small173x49881.frame)
        (T:=50402) ?_ ⟨Small173x49881.rule, rfl, Small173x49881.primitive,
        Small173x49881.aligned, Small173x49881.least⟩
      rcases h with rfl | rfl <;> first | left; rfl | right; rfl
    refine useOrder ?_ (Bound75.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
"""
        elif caps:
            s+=f"""  · refine useOrder ?_ ({labels[k]}.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
"""
    s+=f"""
theorem every_order (d : Second.Split {m}) (M : Nat) (size : {size}) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A={n-5}-a := by omega
    have b1 : B={n-4}-b := by omega
    have c1 : C={n-2}-c := by omega
    subst A B C
"""
    counts=dict(a=n-4,b=n-3,c=n-1)
    for z,l in counts.items():
        s+=f"    have h{z} : "+" ∨ ".join(f"{z} = {k}"for k in range(l))+" := by omega\n"
    s+="    "+" <;>\n      ".join(f"rcases h{z} with "+" | ".join(["rfl"]*l)for z,l in counts.items())+"\n"
    for k in range(num*2):
        s+=f"    · exact cover{min(k,num*2-1-k)} _ (Or.{'inl'if k<num else 'inr'} rfl) _ size\n"
    return s+f"""
#print axioms every_order
end Direct{n}
"""

if __name__=='__main__':
    for k in sys.argv[2:] or ['10']:
        Path(f"Direct{k}.lean").write_text(assemble(Path(sys.argv[1]),int(k)))
