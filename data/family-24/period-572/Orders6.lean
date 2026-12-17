import OneGate
import Small53x27830
import Small53x90452
import Small53x636001
import Small53x1062774
import Small53x62141
import Small53x23305
import Small53x156806
import Small53x393929
import Small53x146945
import Small53x73676
import Small53x198296
import Small53x2075473
import Small53x162057
import Small53x27151
import Small53x99138

/-! All 15 orders at reference length 6, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Orders6

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 4) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 412 (twice F.unit)

theorem useOrder {d e : Second.Split 4} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 4) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

def rep0 : Second.Split 4 := ⟨0,0,0,1,2,4,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 4) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x27830.split) (F:=Small53x27830.frame) (T:=28127) ?_
      ⟨Small53x27830.rule, rfl, Small53x27830.primitive, Small53x27830.aligned, Small53x27830.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 4) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x90452.split) (F:=Small53x90452.frame) (T:=90785) ?_
      ⟨Small53x90452.rule, rfl, Small53x90452.primitive, Small53x90452.aligned, Small53x90452.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 4) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x636001.split) (F:=Small53x636001.frame) (T:=636466) ?_
      ⟨Small53x636001.rule, rfl, Small53x636001.primitive, Small53x636001.aligned, Small53x636001.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 4) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x1062774.split) (F:=Small53x1062774.frame) (T:=1063078) ?_
      ⟨Small53x1062774.rule, rfl, Small53x1062774.primitive, Small53x1062774.aligned, Small53x1062774.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 4) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x62141.split) (F:=Small53x62141.frame) (T:=62445) ?_
      ⟨Small53x62141.rule, rfl, Small53x62141.primitive, Small53x62141.aligned, Small53x62141.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 4) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x23305.split) (F:=Small53x23305.frame) (T:=23424) ?_
      ⟨Small53x23305.rule, rfl, Small53x23305.primitive, Small53x23305.aligned, Small53x23305.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 4) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x156806.split) (F:=Small53x156806.frame) (T:=156901) ?_
      ⟨Small53x156806.rule, rfl, Small53x156806.primitive, Small53x156806.aligned, Small53x156806.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 4 := ⟨0,1,2,1,1,2,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 4) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x393929.split) (F:=Small53x393929.frame) (T:=394282) ?_
      ⟨Small53x393929.rule, rfl, Small53x393929.primitive, Small53x393929.aligned, Small53x393929.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 4) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x146945.split) (F:=Small53x146945.frame) (T:=147258) ?_
      ⟨Small53x146945.rule, rfl, Small53x146945.primitive, Small53x146945.aligned, Small53x146945.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 4) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x73676.split) (F:=Small53x73676.frame) (T:=73986) ?_
      ⟨Small53x73676.rule, rfl, Small53x73676.primitive, Small53x73676.aligned, Small53x73676.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 4) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x198296.split) (F:=Small53x198296.frame) (T:=198609) ?_
      ⟨Small53x198296.rule, rfl, Small53x198296.primitive, Small53x198296.aligned, Small53x198296.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 4 := ⟨0,2,1,1,0,3,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 4) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x2075473.split) (F:=Small53x2075473.frame) (T:=2075798) ?_
      ⟨Small53x2075473.rule, rfl, Small53x2075473.primitive, Small53x2075473.aligned, Small53x2075473.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 4) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x162057.split) (F:=Small53x162057.frame) (T:=162362) ?_
      ⟨Small53x162057.rule, rfl, Small53x162057.primitive, Small53x162057.aligned, Small53x162057.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 4) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x27151.split) (F:=Small53x27151.frame) (T:=27500) ?_
      ⟨Small53x27151.rule, rfl, Small53x27151.primitive, Small53x27151.aligned, Small53x27151.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 4) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = 53) : HasOrder d M := by
  subst M
  · refine useOrder (e:=Small53x99138.split) (F:=Small53x99138.frame) (T:=99480) ?_
      ⟨Small53x99138.rule, rfl, Small53x99138.primitive, Small53x99138.aligned, Small53x99138.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 4) (M : Nat) (size : M = 53) : HasOrder d M := by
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
