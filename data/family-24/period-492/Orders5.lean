import Small43x859944
import Small43x10797794
import Small43x440977
import Small43x890732

/-! All 4 orders at reference length 5, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Orders5

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 3) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 3),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 332 (twice F.unit)

theorem useOrder {d e : Second.Split 3} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 3) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,len,p,(same_iff d e).mpr a,walk,hw⟩

def rep0 : Second.Split 3 := ⟨0,0,0,0,1,3,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 3) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 43) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small43x859944.split) (F:=Small43x859944.frame) (T:=860187) ?_
      ⟨Small43x859944.rule, rfl, Small43x859944.primitive, Small43x859944.aligned, Small43x859944.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 3 := ⟨0,0,1,0,1,2,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 3) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 43) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small43x10797794.split) (F:=Small43x10797794.frame) (T:=10798075) ?_
      ⟨Small43x10797794.rule, rfl, Small43x10797794.primitive, Small43x10797794.aligned, Small43x10797794.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 3 := ⟨0,0,2,0,1,1,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 3) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 43) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small43x440977.split) (F:=Small43x440977.frame) (T:=441231) ?_
      ⟨Small43x440977.rule, rfl, Small43x440977.primitive, Small43x440977.aligned, Small43x440977.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 3 := ⟨0,0,3,0,1,0,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 3) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 43) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small43x890732.split) (F:=Small43x890732.frame) (T:=891013) ?_
      ⟨Small43x890732.rule, rfl, Small43x890732.primitive, Small43x890732.aligned, Small43x890732.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 3) (M : Nat) (size : M = 43) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=0-a := by omega
    have b1 : B=1-b := by omega
    have c1 : C=3-c := by omega
    subst A B C
    have ha : a = 0 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases ha with rfl <;>
      rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    · exact cover0 _ (Or.inl rfl) _ size
    · exact cover1 _ (Or.inl rfl) _ size
    · exact cover2 _ (Or.inl rfl) _ size
    · exact cover3 _ (Or.inl rfl) _ size
    · exact cover3 _ (Or.inr rfl) _ size
    · exact cover2 _ (Or.inr rfl) _ size
    · exact cover1 _ (Or.inr rfl) _ size
    · exact cover0 _ (Or.inr rfl) _ size

#print axioms every_order
end Orders5
