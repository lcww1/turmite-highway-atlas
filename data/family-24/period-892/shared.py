from pathlib import Path
import csv,sys
def read(d,f):
    with (d/(f+'.csv')).open()as p:return list(csv.DictReader(p))
def source(d):
    c=read(d,'chain')[0]
    tail=c['rule'][75:]
    assert c['parent']=='265'and len(tail)==152
    body="""import Order265
import Carry13x265
import Carry14x265

/-! One suffix shared by three different reference lengths. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Shared
open Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def suffix := Lift.literal 151 """+str([i for i,r in enumerate(tail)if r=='R'])+"""
def bound (n : Nat) := 6*n-3+152
def bit (n j : Nat) : Rotor :=
  if j < 6*n-3 then (if j%n=n-2 then .right else .left)
  else if j < bound n then letter suffix (j-(6*n-3)) else .right

def common (n k : Nat) : Word :=
  ⟨(List.range (bound n+k)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp [bound] at t⟩

theorem length (n k : Nat) : (common n k).turns.length = bound n+k := by simp [common]
theorem get {n k j : Nat} (h : j < bound n+k) :
    letter (common n k) j = bit n j := by
  rw [letter,length,Nat.mod_eq_of_lt h]
  simp [common,h]

def unbordered (n : Nat) : Bool :=
  (List.range (bound n-1)).all fun i =>
    (List.range 68).any fun j =>
      decide (j+(i+1) ≤ bound n ∧ bit n j ≠ bit n (j+(i+1)))

theorem prim {n : Nat} (k : Nat) (z : Primitive (common n 0))
    (h : unbordered n = true) (l : bit n 0 = .left) :
    Primitive (common n k) := by
  cases k with
  | zero => exact z
  | succ k =>
    intro q hq hlen per
    rw [length] at hlen
    by_cases b : q < bound n
    · simp only [unbordered,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at h
      obtain ⟨j,_,u,v⟩ := h (q-1) (by omega)
      rw [Nat.sub_add_cancel hq] at u v
      have e := per j
      rw [get (by omega),get (by omega)] at e
      exact v e
    · have e := per 0
      rw [Nat.zero_add,get (by omega),get (by omega),l] at e
      have a : ¬q < 6*n-3 := by unfold bound at b;omega
      simp [bit,b,a] at e

theorem preserves {w : Word} {n B : Nat} (hb : B ≤ bound n)
    (a : Agrees w (common n 0) B) (k : Nat) : Agrees w (common n k) B := by
  intro j hj
  rw [a j hj,get (by omega),get (by omega)]

"""
    for n,mod,r in [(12,'Order265',read(d,'fixed12')[265]),(13,'Carry13x265',c),(14,'Carry14x265',next(q for q in read(d,'extend')if q['parent']=='265'))]:
        t=r['time'];b=r['threshold']
        assert r['rule'][6*n-3:]==tail[:int(b)-(6*n-3)]
        body+=f"""theorem at{n} (k : Nat) :
    Primitive (common {n} k) ∧
    RawEntry (common {n} k) {mod}.split {t} {mod}.frame ∧
    AlignedWalk (common {n} k) {mod}.split {t} {mod}.frame ∧
    Highway (fun j => orbit (common {n} k) ({t}+j)) {r['period']} ({r['dx']},{r['dy']}) := by
  have a : Agrees {mod}.rule (common {n} 0) {b} := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend {mod}.origin {mod}.prefix_agrees (by decide)
    (Balance.covered {mod}.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at{n}

"""
    return body+'end Shared\n'
if __name__=='__main__':Path('Shared.lean').write_text(source(Path(sys.argv[1])))
