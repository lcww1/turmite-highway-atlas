import Small55x14254
import Small55x28211
import Small55x32686
import Small55x66434
import Small55x199381
import Small55x112503
import Small55x42271
import Small55x31014
import Small55x47636
import Small55x96125
import Small55x23200
import Small55x165216
import Small55x15782
import Small55x34321
import Small55x26511
import Bound00
import Bound01
import Bound02
import Bound03
import Bound04
import Bound05
import Bound06
import Bound07
import Bound08
import Bound09
import Bound10
import Bound11
import Bound12
import Bound13
import Bound14

/-! Every order of the 29-right family at reference length six,
at a single common rule length and throughout an infinite interval. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace AllFifteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 4) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 4),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 412 (twice F.unit)

theorem useOrder {d e : Second.Split 4} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 4) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,size,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,size,p,(same_iff d e).mpr a,walk,hw⟩

def rep0 : Second.Split 4 := ⟨0,0,0,1,2,4,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 4) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x14254.split) (F:=Small55x14254.frame) (T:=14550) ?_
      ⟨Small55x14254.rule, rfl, Small55x14254.primitive, Small55x14254.aligned, Small55x14254.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound00.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 4) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x28211.split) (F:=Small55x28211.frame) (T:=28322) ?_
      ⟨Small55x28211.rule, rfl, Small55x28211.primitive, Small55x28211.aligned, Small55x28211.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound01.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 4) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x32686.split) (F:=Small55x32686.frame) (T:=33007) ?_
      ⟨Small55x32686.rule, rfl, Small55x32686.primitive, Small55x32686.aligned, Small55x32686.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound02.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 4) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x66434.split) (F:=Small55x66434.frame) (T:=66743) ?_
      ⟨Small55x66434.rule, rfl, Small55x66434.primitive, Small55x66434.aligned, Small55x66434.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound03.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 4) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x199381.split) (F:=Small55x199381.frame) (T:=199723) ?_
      ⟨Small55x199381.rule, rfl, Small55x199381.primitive, Small55x199381.aligned, Small55x199381.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound04.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 4) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x112503.split) (F:=Small55x112503.frame) (T:=112814) ?_
      ⟨Small55x112503.rule, rfl, Small55x112503.primitive, Small55x112503.aligned, Small55x112503.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound05.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 4) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x42271.split) (F:=Small55x42271.frame) (T:=42600) ?_
      ⟨Small55x42271.rule, rfl, Small55x42271.primitive, Small55x42271.aligned, Small55x42271.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound06.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 4 := ⟨0,1,2,1,1,2,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 4) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x31014.split) (F:=Small55x31014.frame) (T:=31117) ?_
      ⟨Small55x31014.rule, rfl, Small55x31014.primitive, Small55x31014.aligned, Small55x31014.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound07.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 4) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x47636.split) (F:=Small55x47636.frame) (T:=47989) ?_
      ⟨Small55x47636.rule, rfl, Small55x47636.primitive, Small55x47636.aligned, Small55x47636.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound08.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 4) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x96125.split) (F:=Small55x96125.frame) (T:=96478) ?_
      ⟨Small55x96125.rule, rfl, Small55x96125.primitive, Small55x96125.aligned, Small55x96125.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound09.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 4) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x23200.split) (F:=Small55x23200.frame) (T:=23713) ?_
      ⟨Small55x23200.rule, rfl, Small55x23200.primitive, Small55x23200.aligned, Small55x23200.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound10.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 4 := ⟨0,2,1,1,0,3,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 4) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x165216.split) (F:=Small55x165216.frame) (T:=165595) ?_
      ⟨Small55x165216.rule, rfl, Small55x165216.primitive, Small55x165216.aligned, Small55x165216.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound11.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 4) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x15782.split) (F:=Small55x15782.frame) (T:=16095) ?_
      ⟨Small55x15782.rule, rfl, Small55x15782.primitive, Small55x15782.aligned, Small55x15782.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound12.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 4) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x34321.split) (F:=Small55x34321.frame) (T:=34624) ?_
      ⟨Small55x34321.rule, rfl, Small55x34321.primitive, Small55x34321.aligned, Small55x34321.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound13.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 4) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small55x26511.split) (F:=Small55x26511.frame) (T:=26828) ?_
      ⟨Small55x26511.rule, rfl, Small55x26511.primitive, Small55x26511.aligned, Small55x26511.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound14.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 4) (M : Nat)
    (size : M = 55 ∨ 108 ≤ M) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=1-a := by omega
    have b1 : B=2-b := by omega
    have c1 : C=4-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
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
end AllFifteen
