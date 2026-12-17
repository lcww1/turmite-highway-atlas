import Small54x267321
import Small54x456741
import Small54x246786
import Small54x413098
import Small54x100480
import Small54x42066
import Small54x71675
import Small54x420276
import Small54x494987
import Small54x343885
import Small54x53313
import Small54x240705
import Small54x54729
import Small54x652202
import Small54x52631

/-! All 15 orders at reference length 6, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Orders6

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 4) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 4),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 412 (twice F.unit)

theorem useOrder {d e : Second.Split 4} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 4) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,len,p,(same_iff d e).mpr a,walk,hw⟩

def rep0 : Second.Split 4 := ⟨0,0,0,1,2,4,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 4) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x267321.split) (F:=Small54x267321.frame) (T:=267616) ?_
      ⟨Small54x267321.rule, rfl, Small54x267321.primitive, Small54x267321.aligned, Small54x267321.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 4) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x456741.split) (F:=Small54x456741.frame) (T:=457067) ?_
      ⟨Small54x456741.rule, rfl, Small54x456741.primitive, Small54x456741.aligned, Small54x456741.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 4) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x246786.split) (F:=Small54x246786.frame) (T:=247119) ?_
      ⟨Small54x246786.rule, rfl, Small54x246786.primitive, Small54x246786.aligned, Small54x246786.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 4) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x413098.split) (F:=Small54x413098.frame) (T:=413419) ?_
      ⟨Small54x413098.rule, rfl, Small54x413098.primitive, Small54x413098.aligned, Small54x413098.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 4) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x100480.split) (F:=Small54x100480.frame) (T:=101009) ?_
      ⟨Small54x100480.rule, rfl, Small54x100480.primitive, Small54x100480.aligned, Small54x100480.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 4) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x42066.split) (F:=Small54x42066.frame) (T:=42415) ?_
      ⟨Small54x42066.rule, rfl, Small54x42066.primitive, Small54x42066.aligned, Small54x42066.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 4) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x71675.split) (F:=Small54x71675.frame) (T:=71996) ?_
      ⟨Small54x71675.rule, rfl, Small54x71675.primitive, Small54x71675.aligned, Small54x71675.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 4 := ⟨0,1,2,1,1,2,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 4) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x420276.split) (F:=Small54x420276.frame) (T:=420605) ?_
      ⟨Small54x420276.rule, rfl, Small54x420276.primitive, Small54x420276.aligned, Small54x420276.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 4) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x494987.split) (F:=Small54x494987.frame) (T:=495134) ?_
      ⟨Small54x494987.rule, rfl, Small54x494987.primitive, Small54x494987.aligned, Small54x494987.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 4) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x343885.split) (F:=Small54x343885.frame) (T:=344009) ?_
      ⟨Small54x343885.rule, rfl, Small54x343885.primitive, Small54x343885.aligned, Small54x343885.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 4) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x53313.split) (F:=Small54x53313.frame) (T:=53618) ?_
      ⟨Small54x53313.rule, rfl, Small54x53313.primitive, Small54x53313.aligned, Small54x53313.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 4 := ⟨0,2,1,1,0,3,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 4) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x240705.split) (F:=Small54x240705.frame) (T:=240844) ?_
      ⟨Small54x240705.rule, rfl, Small54x240705.primitive, Small54x240705.aligned, Small54x240705.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 4) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x54729.split) (F:=Small54x54729.frame) (T:=55033) ?_
      ⟨Small54x54729.rule, rfl, Small54x54729.primitive, Small54x54729.aligned, Small54x54729.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 4) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x652202.split) (F:=Small54x652202.frame) (T:=652551) ?_
      ⟨Small54x652202.rule, rfl, Small54x652202.primitive, Small54x652202.aligned, Small54x652202.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 4) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = 54) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small54x52631.split) (F:=Small54x52631.frame) (T:=53010) ?_
      ⟨Small54x52631.rule, rfl, Small54x52631.primitive, Small54x52631.aligned, Small54x52631.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 4) (M : Nat) (size : M = 54) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=1-a := by omega
    have b1 : B=2-b := by omega
    have c1 : C=4-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact cover0 _ (Or.inl rfl) _ size
    · exact cover1 _ (Or.inl rfl) _ size
    · exact cover2 _ (Or.inl rfl) _ size
    · exact cover3 _ (Or.inl rfl) _ size
    · exact cover4 _ (Or.inl rfl) _ size
    · exact cover5 _ (Or.inl rfl) _ size
    · exact cover6 _ (Or.inl rfl) _ size
    · exact cover7 _ (Or.inl rfl) _ size
    · exact cover8 _ (Or.inl rfl) _ size
    · exact cover9 _ (Or.inl rfl) _ size
    · exact cover10 _ (Or.inl rfl) _ size
    · exact cover11 _ (Or.inl rfl) _ size
    · exact cover12 _ (Or.inl rfl) _ size
    · exact cover13 _ (Or.inl rfl) _ size
    · exact cover14 _ (Or.inl rfl) _ size
    · exact cover14 _ (Or.inr rfl) _ size
    · exact cover13 _ (Or.inr rfl) _ size
    · exact cover12 _ (Or.inr rfl) _ size
    · exact cover11 _ (Or.inr rfl) _ size
    · exact cover10 _ (Or.inr rfl) _ size
    · exact cover9 _ (Or.inr rfl) _ size
    · exact cover8 _ (Or.inr rfl) _ size
    · exact cover7 _ (Or.inr rfl) _ size
    · exact cover6 _ (Or.inr rfl) _ size
    · exact cover5 _ (Or.inr rfl) _ size
    · exact cover4 _ (Or.inr rfl) _ size
    · exact cover3 _ (Or.inr rfl) _ size
    · exact cover2 _ (Or.inr rfl) _ size
    · exact cover1 _ (Or.inr rfl) _ size
    · exact cover0 _ (Or.inr rfl) _ size

#print axioms every_order
end Orders6
