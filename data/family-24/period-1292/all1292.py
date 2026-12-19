"""Generate the finite reduction for both phases and for the payload theorem."""
from pathlib import Path
import sys,csv
def shorten(i,q,common):
    n='Ref17x'+str(i).zfill(3)
    T=q['time'];B=int(q['threshold'])
    full=(q['rule']*B)[:B]
    ins=''
    for k in range(common,B):
        assert (full[:k]*B)[:B]==full and full[:k] not in (full[:k]*2)[1:-1]
        marks=[j for j,c in enumerate(full[:k])if c=='R']
        ins+=f'def shorter{i}x{k} := Lift.literal {k-1} {marks}\n'
    ins+=f'''
theorem narrow{i} (M : Nat) (size : {common} ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
    AlignedWalk v {n}.split {T} {n}.frame ∧
    Highway (fun j => orbit v ({T}+j)) 1292 (twice {n}.frame.unit) := by
'''
    for k in range(common,B):
        w=f'shorter{i}x{k}'
        ins+=f'''  by_cases h{k} : M = {k}
  · subst M
    have a : Agrees {n}.rule {w} {B} := CheckPrefix.sound (by decide +kernel)
    obtain ⟨e,u⟩ := Reachability.extend {n}.origin {n}.prefix_agrees
      (by decide) (Balance.covered {n}.bounded) a
    exact ⟨{w}, by rw [{w},Lift.length], Completion.checked (by decide +kernel),
      Reachability.realised e.lift u, Lift.carried e.lift u⟩
'''
    return ins+f'  exact {n}.every M (by omega)\n#print axioms narrow{i}\n\n'
def join(src):
    rows=list(csv.DictReader((src/'fixed17.csv').open()))
    assert [int(r['order'])for r in rows]==list(range(1456))
    bound=max(int(r['threshold'])for r in rows)
    common=max(int(r['earliest_contiguous']) for r in csv.DictReader((src/'lengths.csv').open()))
    wrap={i for i,q in enumerate(rows)if int(q["threshold"])>common}
    s='import OneGate\n'+''.join(f'import Ref17x{i:03}\n'for i in range(1456))+"""
/-! All 2912 phases at reference seventeen. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace All1292
set_option maxHeartbeats 600000000
set_option maxRecDepth 15000

def HasOrder (d : Second.Split 15) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 1292 (twice F.unit)

def Free (d : Second.Split 15) (k : Nat) :=
  ∃ (e : Second.Split 15) (T : Nat) (F : Frame),
    Same (turns d) (turns e) ∧ Diversity.Many e T F {bound} k

theorem useOrder {d e : Second.Split 15} {w : Word} {T : Nat} {F : Frame} {M k : Nat}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 15) (twice F.unit))
    (c : RawEntry w e T F) (l : Lift.Compatible 15 w)
    {B : Nat} (u : ∀ p, FreeTurn.count w p T ≤ B) (j : B ≤ {bound}) :
    HasOrder d M ∧ Free d k := by
  have z : Covers w T {bound} := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  refine ⟨?_, e,T,F,(same_iff d e).mpr a,Diversity.many c l (by decide) z k⟩
  obtain ⟨v,len,p,walk,_⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

"""
    for i in sorted(wrap):s+=shorten(i,rows[i],common)
    s+="""theorem both (d : Second.Split 15) (M k : Nat) (size : {common} ≤ M) :
    HasOrder d M ∧ Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=12-a := by omega
    have b1 : B=13-b := by omega
    have c1 : C=15-c := by omega
    subst A B C
"""
    for v,n in zip('abc',[13,14,16]):
        s+='    have h'+v+' : '+' ∨ '.join(v+' = '+str(j)for j in range(n))+' := by omega\n'
    s+='    '+' <;>\n      '.join('rcases h'+v+' with '+' | '.join(['rfl']*n)for v,n in zip('abc',[13,14,16]))+'\n'
    for j in range(2912):
        i=min(j,2911-j)
        q=rows[i]
        phase=int(q['a'])*224+int(q['b'])*16+int(q['c'])
        assert min(phase,2911-phase)==i
        label=f'Ref17x{i:03}'
        use="narrow"+str(i) if i in wrap else label+".every"
        s+=f"""    · exact useOrder (e:={label}.split) (Or.{'inl' if phase==j else 'inr'} rfl)
        ({use} M (by omega)) {label}.origin {label}.prefix_agrees
        {label}.bounded (by decide)
"""
    return (s+"""
theorem every_order (d : Second.Split 15) (M : Nat) (h : {common} ≤ M) : HasOrder d M :=
  (both d M 0 h).1

theorem any_payload (d : Second.Split 15) (k : Nat) : Free d k :=
  (both d {bound} k (by decide)).2

#print axioms every_order
#print axioms any_payload
end All1292
""").replace("{bound}",str(bound)).replace("{common}",str(common))
if __name__=='__main__':Path("All1292.lean").write_text(join(Path(sys.argv[1])))
