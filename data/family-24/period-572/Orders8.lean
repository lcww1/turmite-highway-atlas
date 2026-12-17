import OneGate
import Small72x20109
import Small72x14521
import Small72x17848
import Small72x36913
import Small72x17984
import Small72x13386
import Small72x19637
import Small72x25631
import Small72x13072
import Small72x48198
import Small72x20307
import Small72x16214
import Small72x12884
import Small72x18809
import Small72x11102
import Small72x22328
import Small72x23424
import Small72x26517
import Small72x21220
import Small72x13187
import Small72x16916
import Small72x26138
import Small72x10223
import Small72x23015
import Small72x21346
import Small72x18588
import Small72x20297
import Small72x25968
import Small72x17830
import Small72x16224
import Small72x33506
import Small72x20301
import Small72x26048
import Small72x22772
import Small72x18345
import Small72x20073
import Small72x37761
import Small72x33300
import Small72x32040
import Small72x13654
import Small72x34621
import Small72x19016
import Small72x19891
import Small72x34209
import Small72x119156
import Small72x148254
import Small72x23691
import Small72x29977
import Small72x20222
import Small72x13016
import Small72x13181
import Small72x18595
import Small72x13975
import Small72x29434
import Small72x14467
import Small72x22720
import Small72x12541
import Small72x38750
import Small72x22446
import Small73x95382
import Small72x35960
import Small72x22836
import Small72x15947
import Small72x18352
import Small72x30260
import Small72x39639
import Small73x65319
import Small72x26853
import Small72x19353
import Small72x18275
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
import Bound15
import Bound16
import Bound17
import Bound18
import Bound19
import Bound20
import Bound21
import Bound22
import Bound23
import Bound24
import Bound25
import Bound26
import Bound27
import Bound28
import Bound29
import Bound30
import Bound31
import Bound32
import Bound33
import Bound34
import Bound35
import Bound36
import Bound37
import Bound38
import Bound39
import Bound40
import Bound41
import Bound42
import Bound43
import Bound44
import Bound45
import Bound46
import Bound47
import Bound48
import Bound49
import Bound50
import Bound51
import Bound52
import Bound53
import Bound54
import Bound55
import Bound56
import Bound57
import Bound58
import Bound59
import Bound60
import Bound61
import Bound62
import Bound63
import Bound64
import Bound65
import Bound66
import Bound67
import Bound68
import Bound69

/-! All 70 orders at reference length 8, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Orders8

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def direct (d : Second.Split 6) : Nat :=
  if (d.a=1 ∧ d.b=3 ∧ d.c=3) ∨ (d.a=2 ∧ d.b=1 ∧ d.c=3) then 73 else
  if (d.a=1 ∧ d.b=4 ∧ d.c=3) ∨ (d.a=2 ∧ d.b=0 ∧ d.c=3) then 73 else
  72
def HasOrder (d : Second.Split 6) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 572 (twice F.unit)

theorem useOrder {d e : Second.Split 6} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 6) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

def rep0 : Second.Split 6 := ⟨0,0,0,3,4,6,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 6) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20109.split) (F:=Small72x20109.frame) (T:=20510) ?_
      ⟨Small72x20109.rule, rfl, Small72x20109.primitive, Small72x20109.aligned, Small72x20109.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound00.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 6 := ⟨0,0,1,3,4,5,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 6) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x14521.split) (F:=Small72x14521.frame) (T:=14664) ?_
      ⟨Small72x14521.rule, rfl, Small72x14521.primitive, Small72x14521.aligned, Small72x14521.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound01.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 6 := ⟨0,0,2,3,4,4,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 6) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x17848.split) (F:=Small72x17848.frame) (T:=18019) ?_
      ⟨Small72x17848.rule, rfl, Small72x17848.primitive, Small72x17848.aligned, Small72x17848.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound02.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 6 := ⟨0,0,3,3,4,3,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 6) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x36913.split) (F:=Small72x36913.frame) (T:=37406) ?_
      ⟨Small72x36913.rule, rfl, Small72x36913.primitive, Small72x36913.aligned, Small72x36913.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound03.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 6 := ⟨0,0,4,3,4,2,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 6) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x17984.split) (F:=Small72x17984.frame) (T:=18383) ?_
      ⟨Small72x17984.rule, rfl, Small72x17984.primitive, Small72x17984.aligned, Small72x17984.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound04.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 6 := ⟨0,0,5,3,4,1,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 6) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13386.split) (F:=Small72x13386.frame) (T:=13879) ?_
      ⟨Small72x13386.rule, rfl, Small72x13386.primitive, Small72x13386.aligned, Small72x13386.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound05.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 6 := ⟨0,0,6,3,4,0,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 6) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x19637.split) (F:=Small72x19637.frame) (T:=20047) ?_
      ⟨Small72x19637.rule, rfl, Small72x19637.primitive, Small72x19637.aligned, Small72x19637.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound06.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 6 := ⟨0,1,0,3,3,6,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 6) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x25631.split) (F:=Small72x25631.frame) (T:=26124) ?_
      ⟨Small72x25631.rule, rfl, Small72x25631.primitive, Small72x25631.aligned, Small72x25631.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound07.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 6 := ⟨0,1,1,3,3,5,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 6) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13072.split) (F:=Small72x13072.frame) (T:=13545) ?_
      ⟨Small72x13072.rule, rfl, Small72x13072.primitive, Small72x13072.aligned, Small72x13072.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound08.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 6 := ⟨0,1,2,3,3,4,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 6) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x48198.split) (F:=Small72x48198.frame) (T:=48671) ?_
      ⟨Small72x48198.rule, rfl, Small72x48198.primitive, Small72x48198.aligned, Small72x48198.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound09.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 6 := ⟨0,1,3,3,3,3,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 6) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20307.split) (F:=Small72x20307.frame) (T:=20721) ?_
      ⟨Small72x20307.rule, rfl, Small72x20307.primitive, Small72x20307.aligned, Small72x20307.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound10.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 6 := ⟨0,1,4,3,3,2,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 6) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x16214.split) (F:=Small72x16214.frame) (T:=16409) ?_
      ⟨Small72x16214.rule, rfl, Small72x16214.primitive, Small72x16214.aligned, Small72x16214.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound11.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 6 := ⟨0,1,5,3,3,1,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 6) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x12884.split) (F:=Small72x12884.frame) (T:=13325) ?_
      ⟨Small72x12884.rule, rfl, Small72x12884.primitive, Small72x12884.aligned, Small72x12884.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound12.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 6 := ⟨0,1,6,3,3,0,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 6) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18809.split) (F:=Small72x18809.frame) (T:=19219) ?_
      ⟨Small72x18809.rule, rfl, Small72x18809.primitive, Small72x18809.aligned, Small72x18809.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound13.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 6 := ⟨0,2,0,3,2,6,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 6) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x11102.split) (F:=Small72x11102.frame) (T:=11595) ?_
      ⟨Small72x11102.rule, rfl, Small72x11102.primitive, Small72x11102.aligned, Small72x11102.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound14.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep15 : Second.Split 6 := ⟨0,2,1,3,2,5,rfl,rfl,rfl⟩

theorem cover15 (d : Second.Split 6) (h : d = rep15 ∨ d = rep15.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x22328.split) (F:=Small72x22328.frame) (T:=22757) ?_
      ⟨Small72x22328.rule, rfl, Small72x22328.primitive, Small72x22328.aligned, Small72x22328.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound15.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep16 : Second.Split 6 := ⟨0,2,2,3,2,4,rfl,rfl,rfl⟩

theorem cover16 (d : Second.Split 6) (h : d = rep16 ∨ d = rep16.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x23424.split) (F:=Small72x23424.frame) (T:=23901) ?_
      ⟨Small72x23424.rule, rfl, Small72x23424.primitive, Small72x23424.aligned, Small72x23424.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound16.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep17 : Second.Split 6 := ⟨0,2,3,3,2,3,rfl,rfl,rfl⟩

theorem cover17 (d : Second.Split 6) (h : d = rep17 ∨ d = rep17.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x26517.split) (F:=Small72x26517.frame) (T:=26934) ?_
      ⟨Small72x26517.rule, rfl, Small72x26517.primitive, Small72x26517.aligned, Small72x26517.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound17.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep18 : Second.Split 6 := ⟨0,2,4,3,2,2,rfl,rfl,rfl⟩

theorem cover18 (d : Second.Split 6) (h : d = rep18 ∨ d = rep18.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x21220.split) (F:=Small72x21220.frame) (T:=21759) ?_
      ⟨Small72x21220.rule, rfl, Small72x21220.primitive, Small72x21220.aligned, Small72x21220.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound18.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep19 : Second.Split 6 := ⟨0,2,5,3,2,1,rfl,rfl,rfl⟩

theorem cover19 (d : Second.Split 6) (h : d = rep19 ∨ d = rep19.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13187.split) (F:=Small72x13187.frame) (T:=13624) ?_
      ⟨Small72x13187.rule, rfl, Small72x13187.primitive, Small72x13187.aligned, Small72x13187.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound19.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep20 : Second.Split 6 := ⟨0,2,6,3,2,0,rfl,rfl,rfl⟩

theorem cover20 (d : Second.Split 6) (h : d = rep20 ∨ d = rep20.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x16916.split) (F:=Small72x16916.frame) (T:=17333) ?_
      ⟨Small72x16916.rule, rfl, Small72x16916.primitive, Small72x16916.aligned, Small72x16916.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound20.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep21 : Second.Split 6 := ⟨0,3,0,3,1,6,rfl,rfl,rfl⟩

theorem cover21 (d : Second.Split 6) (h : d = rep21 ∨ d = rep21.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x26138.split) (F:=Small72x26138.frame) (T:=26563) ?_
      ⟨Small72x26138.rule, rfl, Small72x26138.primitive, Small72x26138.aligned, Small72x26138.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound21.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep22 : Second.Split 6 := ⟨0,3,1,3,1,5,rfl,rfl,rfl⟩

theorem cover22 (d : Second.Split 6) (h : d = rep22 ∨ d = rep22.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x10223.split) (F:=Small72x10223.frame) (T:=10716) ?_
      ⟨Small72x10223.rule, rfl, Small72x10223.primitive, Small72x10223.aligned, Small72x10223.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound22.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep23 : Second.Split 6 := ⟨0,3,2,3,1,4,rfl,rfl,rfl⟩

theorem cover23 (d : Second.Split 6) (h : d = rep23 ∨ d = rep23.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x23015.split) (F:=Small72x23015.frame) (T:=23445) ?_
      ⟨Small72x23015.rule, rfl, Small72x23015.primitive, Small72x23015.aligned, Small72x23015.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound23.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep24 : Second.Split 6 := ⟨0,3,3,3,1,3,rfl,rfl,rfl⟩

theorem cover24 (d : Second.Split 6) (h : d = rep24 ∨ d = rep24.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x21346.split) (F:=Small72x21346.frame) (T:=21803) ?_
      ⟨Small72x21346.rule, rfl, Small72x21346.primitive, Small72x21346.aligned, Small72x21346.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound24.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep25 : Second.Split 6 := ⟨0,3,4,3,1,2,rfl,rfl,rfl⟩

theorem cover25 (d : Second.Split 6) (h : d = rep25 ∨ d = rep25.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18588.split) (F:=Small72x18588.frame) (T:=19131) ?_
      ⟨Small72x18588.rule, rfl, Small72x18588.primitive, Small72x18588.aligned, Small72x18588.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound25.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep26 : Second.Split 6 := ⟨0,3,5,3,1,1,rfl,rfl,rfl⟩

theorem cover26 (d : Second.Split 6) (h : d = rep26 ∨ d = rep26.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20297.split) (F:=Small72x20297.frame) (T:=20729) ?_
      ⟨Small72x20297.rule, rfl, Small72x20297.primitive, Small72x20297.aligned, Small72x20297.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound26.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep27 : Second.Split 6 := ⟨0,3,6,3,1,0,rfl,rfl,rfl⟩

theorem cover27 (d : Second.Split 6) (h : d = rep27 ∨ d = rep27.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x25968.split) (F:=Small72x25968.frame) (T:=26393) ?_
      ⟨Small72x25968.rule, rfl, Small72x25968.primitive, Small72x25968.aligned, Small72x25968.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound27.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep28 : Second.Split 6 := ⟨0,4,0,3,0,6,rfl,rfl,rfl⟩

theorem cover28 (d : Second.Split 6) (h : d = rep28 ∨ d = rep28.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x17830.split) (F:=Small72x17830.frame) (T:=18323) ?_
      ⟨Small72x17830.rule, rfl, Small72x17830.primitive, Small72x17830.aligned, Small72x17830.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound28.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep29 : Second.Split 6 := ⟨0,4,1,3,0,5,rfl,rfl,rfl⟩

theorem cover29 (d : Second.Split 6) (h : d = rep29 ∨ d = rep29.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x16224.split) (F:=Small72x16224.frame) (T:=16649) ?_
      ⟨Small72x16224.rule, rfl, Small72x16224.primitive, Small72x16224.aligned, Small72x16224.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound29.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep30 : Second.Split 6 := ⟨0,4,2,3,0,4,rfl,rfl,rfl⟩

theorem cover30 (d : Second.Split 6) (h : d = rep30 ∨ d = rep30.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x33506.split) (F:=Small72x33506.frame) (T:=33999) ?_
      ⟨Small72x33506.rule, rfl, Small72x33506.primitive, Small72x33506.aligned, Small72x33506.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound30.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep31 : Second.Split 6 := ⟨0,4,3,3,0,3,rfl,rfl,rfl⟩

theorem cover31 (d : Second.Split 6) (h : d = rep31 ∨ d = rep31.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20301.split) (F:=Small72x20301.frame) (T:=20726) ?_
      ⟨Small72x20301.rule, rfl, Small72x20301.primitive, Small72x20301.aligned, Small72x20301.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound31.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep32 : Second.Split 6 := ⟨0,4,4,3,0,2,rfl,rfl,rfl⟩

theorem cover32 (d : Second.Split 6) (h : d = rep32 ∨ d = rep32.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x26048.split) (F:=Small72x26048.frame) (T:=26473) ?_
      ⟨Small72x26048.rule, rfl, Small72x26048.primitive, Small72x26048.aligned, Small72x26048.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound32.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep33 : Second.Split 6 := ⟨0,4,5,3,0,1,rfl,rfl,rfl⟩

theorem cover33 (d : Second.Split 6) (h : d = rep33 ∨ d = rep33.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x22772.split) (F:=Small72x22772.frame) (T:=23205) ?_
      ⟨Small72x22772.rule, rfl, Small72x22772.primitive, Small72x22772.aligned, Small72x22772.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound33.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep34 : Second.Split 6 := ⟨0,4,6,3,0,0,rfl,rfl,rfl⟩

theorem cover34 (d : Second.Split 6) (h : d = rep34 ∨ d = rep34.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18345.split) (F:=Small72x18345.frame) (T:=18791) ?_
      ⟨Small72x18345.rule, rfl, Small72x18345.primitive, Small72x18345.aligned, Small72x18345.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound34.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep35 : Second.Split 6 := ⟨1,0,0,2,4,6,rfl,rfl,rfl⟩

theorem cover35 (d : Second.Split 6) (h : d = rep35 ∨ d = rep35.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20073.split) (F:=Small72x20073.frame) (T:=20510) ?_
      ⟨Small72x20073.rule, rfl, Small72x20073.primitive, Small72x20073.aligned, Small72x20073.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound35.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep36 : Second.Split 6 := ⟨1,0,1,2,4,5,rfl,rfl,rfl⟩

theorem cover36 (d : Second.Split 6) (h : d = rep36 ∨ d = rep36.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x37761.split) (F:=Small72x37761.frame) (T:=37941) ?_
      ⟨Small72x37761.rule, rfl, Small72x37761.primitive, Small72x37761.aligned, Small72x37761.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound36.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep37 : Second.Split 6 := ⟨1,0,2,2,4,4,rfl,rfl,rfl⟩

theorem cover37 (d : Second.Split 6) (h : d = rep37 ∨ d = rep37.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x33300.split) (F:=Small72x33300.frame) (T:=33710) ?_
      ⟨Small72x33300.rule, rfl, Small72x33300.primitive, Small72x33300.aligned, Small72x33300.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound37.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep38 : Second.Split 6 := ⟨1,0,3,2,4,3,rfl,rfl,rfl⟩

theorem cover38 (d : Second.Split 6) (h : d = rep38 ∨ d = rep38.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x32040.split) (F:=Small72x32040.frame) (T:=32183) ?_
      ⟨Small72x32040.rule, rfl, Small72x32040.primitive, Small72x32040.aligned, Small72x32040.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound38.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep39 : Second.Split 6 := ⟨1,0,4,2,4,2,rfl,rfl,rfl⟩

theorem cover39 (d : Second.Split 6) (h : d = rep39 ∨ d = rep39.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13654.split) (F:=Small72x13654.frame) (T:=13789) ?_
      ⟨Small72x13654.rule, rfl, Small72x13654.primitive, Small72x13654.aligned, Small72x13654.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound39.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep40 : Second.Split 6 := ⟨1,0,5,2,4,1,rfl,rfl,rfl⟩

theorem cover40 (d : Second.Split 6) (h : d = rep40 ∨ d = rep40.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x34621.split) (F:=Small72x34621.frame) (T:=35034) ?_
      ⟨Small72x34621.rule, rfl, Small72x34621.primitive, Small72x34621.aligned, Small72x34621.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound40.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep41 : Second.Split 6 := ⟨1,0,6,2,4,0,rfl,rfl,rfl⟩

theorem cover41 (d : Second.Split 6) (h : d = rep41 ∨ d = rep41.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x19016.split) (F:=Small72x19016.frame) (T:=19706) ?_
      ⟨Small72x19016.rule, rfl, Small72x19016.primitive, Small72x19016.aligned, Small72x19016.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound41.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep42 : Second.Split 6 := ⟨1,1,0,2,3,6,rfl,rfl,rfl⟩

theorem cover42 (d : Second.Split 6) (h : d = rep42 ∨ d = rep42.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x19891.split) (F:=Small72x19891.frame) (T:=20354) ?_
      ⟨Small72x19891.rule, rfl, Small72x19891.primitive, Small72x19891.aligned, Small72x19891.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound42.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep43 : Second.Split 6 := ⟨1,1,1,2,3,5,rfl,rfl,rfl⟩

theorem cover43 (d : Second.Split 6) (h : d = rep43 ∨ d = rep43.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x34209.split) (F:=Small72x34209.frame) (T:=34648) ?_
      ⟨Small72x34209.rule, rfl, Small72x34209.primitive, Small72x34209.aligned, Small72x34209.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound43.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep44 : Second.Split 6 := ⟨1,1,2,2,3,4,rfl,rfl,rfl⟩

theorem cover44 (d : Second.Split 6) (h : d = rep44 ∨ d = rep44.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x119156.split) (F:=Small72x119156.frame) (T:=119597) ?_
      ⟨Small72x119156.rule, rfl, Small72x119156.primitive, Small72x119156.aligned, Small72x119156.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound44.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep45 : Second.Split 6 := ⟨1,1,3,2,3,3,rfl,rfl,rfl⟩

theorem cover45 (d : Second.Split 6) (h : d = rep45 ∨ d = rep45.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x148254.split) (F:=Small72x148254.frame) (T:=148692) ?_
      ⟨Small72x148254.rule, rfl, Small72x148254.primitive, Small72x148254.aligned, Small72x148254.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound45.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep46 : Second.Split 6 := ⟨1,1,4,2,3,2,rfl,rfl,rfl⟩

theorem cover46 (d : Second.Split 6) (h : d = rep46 ∨ d = rep46.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x23691.split) (F:=Small72x23691.frame) (T:=24108) ?_
      ⟨Small72x23691.rule, rfl, Small72x23691.primitive, Small72x23691.aligned, Small72x23691.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound46.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep47 : Second.Split 6 := ⟨1,1,5,2,3,1,rfl,rfl,rfl⟩

theorem cover47 (d : Second.Split 6) (h : d = rep47 ∨ d = rep47.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x29977.split) (F:=Small72x29977.frame) (T:=30416) ?_
      ⟨Small72x29977.rule, rfl, Small72x29977.primitive, Small72x29977.aligned, Small72x29977.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound47.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep48 : Second.Split 6 := ⟨1,1,6,2,3,0,rfl,rfl,rfl⟩

theorem cover48 (d : Second.Split 6) (h : d = rep48 ∨ d = rep48.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x20222.split) (F:=Small72x20222.frame) (T:=20639) ?_
      ⟨Small72x20222.rule, rfl, Small72x20222.primitive, Small72x20222.aligned, Small72x20222.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound48.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep49 : Second.Split 6 := ⟨1,2,0,2,2,6,rfl,rfl,rfl⟩

theorem cover49 (d : Second.Split 6) (h : d = rep49 ∨ d = rep49.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13016.split) (F:=Small72x13016.frame) (T:=13445) ?_
      ⟨Small72x13016.rule, rfl, Small72x13016.primitive, Small72x13016.aligned, Small72x13016.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound49.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep50 : Second.Split 6 := ⟨1,2,1,2,2,5,rfl,rfl,rfl⟩

theorem cover50 (d : Second.Split 6) (h : d = rep50 ∨ d = rep50.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13181.split) (F:=Small72x13181.frame) (T:=13610) ?_
      ⟨Small72x13181.rule, rfl, Small72x13181.primitive, Small72x13181.aligned, Small72x13181.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound50.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep51 : Second.Split 6 := ⟨1,2,2,2,2,4,rfl,rfl,rfl⟩

theorem cover51 (d : Second.Split 6) (h : d = rep51 ∨ d = rep51.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18595.split) (F:=Small72x18595.frame) (T:=19020) ?_
      ⟨Small72x18595.rule, rfl, Small72x18595.primitive, Small72x18595.aligned, Small72x18595.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound51.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep52 : Second.Split 6 := ⟨1,2,3,2,2,3,rfl,rfl,rfl⟩

theorem cover52 (d : Second.Split 6) (h : d = rep52 ∨ d = rep52.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x13975.split) (F:=Small72x13975.frame) (T:=14404) ?_
      ⟨Small72x13975.rule, rfl, Small72x13975.primitive, Small72x13975.aligned, Small72x13975.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound52.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep53 : Second.Split 6 := ⟨1,2,4,2,2,2,rfl,rfl,rfl⟩

theorem cover53 (d : Second.Split 6) (h : d = rep53 ∨ d = rep53.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x29434.split) (F:=Small72x29434.frame) (T:=29871) ?_
      ⟨Small72x29434.rule, rfl, Small72x29434.primitive, Small72x29434.aligned, Small72x29434.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound53.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep54 : Second.Split 6 := ⟨1,2,5,2,2,1,rfl,rfl,rfl⟩

theorem cover54 (d : Second.Split 6) (h : d = rep54 ∨ d = rep54.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x14467.split) (F:=Small72x14467.frame) (T:=14920) ?_
      ⟨Small72x14467.rule, rfl, Small72x14467.primitive, Small72x14467.aligned, Small72x14467.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound54.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep55 : Second.Split 6 := ⟨1,2,6,2,2,0,rfl,rfl,rfl⟩

theorem cover55 (d : Second.Split 6) (h : d = rep55 ∨ d = rep55.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x22720.split) (F:=Small72x22720.frame) (T:=23173) ?_
      ⟨Small72x22720.rule, rfl, Small72x22720.primitive, Small72x22720.aligned, Small72x22720.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound55.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep56 : Second.Split 6 := ⟨1,3,0,2,1,6,rfl,rfl,rfl⟩

theorem cover56 (d : Second.Split 6) (h : d = rep56 ∨ d = rep56.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x12541.split) (F:=Small72x12541.frame) (T:=12660) ?_
      ⟨Small72x12541.rule, rfl, Small72x12541.primitive, Small72x12541.aligned, Small72x12541.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound56.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep57 : Second.Split 6 := ⟨1,3,1,2,1,5,rfl,rfl,rfl⟩

theorem cover57 (d : Second.Split 6) (h : d = rep57 ∨ d = rep57.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x38750.split) (F:=Small72x38750.frame) (T:=39173) ?_
      ⟨Small72x38750.rule, rfl, Small72x38750.primitive, Small72x38750.aligned, Small72x38750.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound57.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep58 : Second.Split 6 := ⟨1,3,2,2,1,4,rfl,rfl,rfl⟩

theorem cover58 (d : Second.Split 6) (h : d = rep58 ∨ d = rep58.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x22446.split) (F:=Small72x22446.frame) (T:=23153) ?_
      ⟨Small72x22446.rule, rfl, Small72x22446.primitive, Small72x22446.aligned, Small72x22446.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound58.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep59 : Second.Split 6 := ⟨1,3,3,2,1,3,rfl,rfl,rfl⟩

theorem cover59 (d : Second.Split 6) (h : d = rep59 ∨ d = rep59.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 73 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small73x95382.split) (F:=Small73x95382.frame) (T:=95839) ?_
      ⟨Small73x95382.rule, rfl, Small73x95382.primitive, Small73x95382.aligned, Small73x95382.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound59.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep60 : Second.Split 6 := ⟨1,3,4,2,1,2,rfl,rfl,rfl⟩

theorem cover60 (d : Second.Split 6) (h : d = rep60 ∨ d = rep60.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x35960.split) (F:=Small72x35960.frame) (T:=36491) ?_
      ⟨Small72x35960.rule, rfl, Small72x35960.primitive, Small72x35960.aligned, Small72x35960.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound60.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep61 : Second.Split 6 := ⟨1,3,5,2,1,1,rfl,rfl,rfl⟩

theorem cover61 (d : Second.Split 6) (h : d = rep61 ∨ d = rep61.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x22836.split) (F:=Small72x22836.frame) (T:=23055) ?_
      ⟨Small72x22836.rule, rfl, Small72x22836.primitive, Small72x22836.aligned, Small72x22836.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound61.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep62 : Second.Split 6 := ⟨1,3,6,2,1,0,rfl,rfl,rfl⟩

theorem cover62 (d : Second.Split 6) (h : d = rep62 ∨ d = rep62.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x15947.split) (F:=Small72x15947.frame) (T:=16372) ?_
      ⟨Small72x15947.rule, rfl, Small72x15947.primitive, Small72x15947.aligned, Small72x15947.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound62.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep63 : Second.Split 6 := ⟨1,4,0,2,0,6,rfl,rfl,rfl⟩

theorem cover63 (d : Second.Split 6) (h : d = rep63 ∨ d = rep63.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18352.split) (F:=Small72x18352.frame) (T:=18767) ?_
      ⟨Small72x18352.rule, rfl, Small72x18352.primitive, Small72x18352.aligned, Small72x18352.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound63.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep64 : Second.Split 6 := ⟨1,4,1,2,0,5,rfl,rfl,rfl⟩

theorem cover64 (d : Second.Split 6) (h : d = rep64 ∨ d = rep64.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x30260.split) (F:=Small72x30260.frame) (T:=30409) ?_
      ⟨Small72x30260.rule, rfl, Small72x30260.primitive, Small72x30260.aligned, Small72x30260.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound64.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep65 : Second.Split 6 := ⟨1,4,2,2,0,4,rfl,rfl,rfl⟩

theorem cover65 (d : Second.Split 6) (h : d = rep65 ∨ d = rep65.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x39639.split) (F:=Small72x39639.frame) (T:=40081) ?_
      ⟨Small72x39639.rule, rfl, Small72x39639.primitive, Small72x39639.aligned, Small72x39639.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound65.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep66 : Second.Split 6 := ⟨1,4,3,2,0,3,rfl,rfl,rfl⟩

theorem cover66 (d : Second.Split 6) (h : d = rep66 ∨ d = rep66.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 73 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small73x65319.split) (F:=Small73x65319.frame) (T:=65758) ?_
      ⟨Small73x65319.rule, rfl, Small73x65319.primitive, Small73x65319.aligned, Small73x65319.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound66.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep67 : Second.Split 6 := ⟨1,4,4,2,0,2,rfl,rfl,rfl⟩

theorem cover67 (d : Second.Split 6) (h : d = rep67 ∨ d = rep67.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x26853.split) (F:=Small72x26853.frame) (T:=27268) ?_
      ⟨Small72x26853.rule, rfl, Small72x26853.primitive, Small72x26853.aligned, Small72x26853.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound67.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep68 : Second.Split 6 := ⟨1,4,5,2,0,1,rfl,rfl,rfl⟩

theorem cover68 (d : Second.Split 6) (h : d = rep68 ∨ d = rep68.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x19353.split) (F:=Small72x19353.frame) (T:=19800) ?_
      ⟨Small72x19353.rule, rfl, Small72x19353.primitive, Small72x19353.aligned, Small72x19353.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound68.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep69 : Second.Split 6 := ⟨1,4,6,2,0,0,rfl,rfl,rfl⟩

theorem cover69 (d : Second.Split 6) (h : d = rep69 ∨ d = rep69.flip)
    (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · have eq : direct d = 72 := by rcases h with rfl | rfl <;> rfl
    rw [eq]
    refine useOrder (e:=Small72x18275.split) (F:=Small72x18275.frame) (T:=18700) ?_
      ⟨Small72x18275.rule, rfl, Small72x18275.primitive, Small72x18275.aligned, Small72x18275.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound69.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 6) (M : Nat) (size : M = direct d ∨ 132 ≤ M) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=3-a := by omega
    have b1 : B=4-b := by omega
    have c1 : C=6-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cover15 _ (Or.inl rfl) _ size
    · exact cover16 _ (Or.inl rfl) _ size
    · exact cover17 _ (Or.inl rfl) _ size
    · exact cover18 _ (Or.inl rfl) _ size
    · exact cover19 _ (Or.inl rfl) _ size
    · exact cover20 _ (Or.inl rfl) _ size
    · exact cover21 _ (Or.inl rfl) _ size
    · exact cover22 _ (Or.inl rfl) _ size
    · exact cover23 _ (Or.inl rfl) _ size
    · exact cover24 _ (Or.inl rfl) _ size
    · exact cover25 _ (Or.inl rfl) _ size
    · exact cover26 _ (Or.inl rfl) _ size
    · exact cover27 _ (Or.inl rfl) _ size
    · exact cover28 _ (Or.inl rfl) _ size
    · exact cover29 _ (Or.inl rfl) _ size
    · exact cover30 _ (Or.inl rfl) _ size
    · exact cover31 _ (Or.inl rfl) _ size
    · exact cover32 _ (Or.inl rfl) _ size
    · exact cover33 _ (Or.inl rfl) _ size
    · exact cover34 _ (Or.inl rfl) _ size
    · exact cover35 _ (Or.inl rfl) _ size
    · exact cover36 _ (Or.inl rfl) _ size
    · exact cover37 _ (Or.inl rfl) _ size
    · exact cover38 _ (Or.inl rfl) _ size
    · exact cover39 _ (Or.inl rfl) _ size
    · exact cover40 _ (Or.inl rfl) _ size
    · exact cover41 _ (Or.inl rfl) _ size
    · exact cover42 _ (Or.inl rfl) _ size
    · exact cover43 _ (Or.inl rfl) _ size
    · exact cover44 _ (Or.inl rfl) _ size
    · exact cover45 _ (Or.inl rfl) _ size
    · exact cover46 _ (Or.inl rfl) _ size
    · exact cover47 _ (Or.inl rfl) _ size
    · exact cover48 _ (Or.inl rfl) _ size
    · exact cover49 _ (Or.inl rfl) _ size
    · exact cover50 _ (Or.inl rfl) _ size
    · exact cover51 _ (Or.inl rfl) _ size
    · exact cover52 _ (Or.inl rfl) _ size
    · exact cover53 _ (Or.inl rfl) _ size
    · exact cover54 _ (Or.inl rfl) _ size
    · exact cover55 _ (Or.inl rfl) _ size
    · exact cover56 _ (Or.inl rfl) _ size
    · exact cover57 _ (Or.inl rfl) _ size
    · exact cover58 _ (Or.inl rfl) _ size
    · exact cover59 _ (Or.inl rfl) _ size
    · exact cover60 _ (Or.inl rfl) _ size
    · exact cover61 _ (Or.inl rfl) _ size
    · exact cover62 _ (Or.inl rfl) _ size
    · exact cover63 _ (Or.inl rfl) _ size
    · exact cover64 _ (Or.inl rfl) _ size
    · exact cover65 _ (Or.inl rfl) _ size
    · exact cover66 _ (Or.inl rfl) _ size
    · exact cover67 _ (Or.inl rfl) _ size
    · exact cover68 _ (Or.inl rfl) _ size
    · exact cover69 _ (Or.inl rfl) _ size
    · exact cover69 _ (Or.inr rfl) _ size
    · exact cover68 _ (Or.inr rfl) _ size
    · exact cover67 _ (Or.inr rfl) _ size
    · exact cover66 _ (Or.inr rfl) _ size
    · exact cover65 _ (Or.inr rfl) _ size
    · exact cover64 _ (Or.inr rfl) _ size
    · exact cover63 _ (Or.inr rfl) _ size
    · exact cover62 _ (Or.inr rfl) _ size
    · exact cover61 _ (Or.inr rfl) _ size
    · exact cover60 _ (Or.inr rfl) _ size
    · exact cover59 _ (Or.inr rfl) _ size
    · exact cover58 _ (Or.inr rfl) _ size
    · exact cover57 _ (Or.inr rfl) _ size
    · exact cover56 _ (Or.inr rfl) _ size
    · exact cover55 _ (Or.inr rfl) _ size
    · exact cover54 _ (Or.inr rfl) _ size
    · exact cover53 _ (Or.inr rfl) _ size
    · exact cover52 _ (Or.inr rfl) _ size
    · exact cover51 _ (Or.inr rfl) _ size
    · exact cover50 _ (Or.inr rfl) _ size
    · exact cover49 _ (Or.inr rfl) _ size
    · exact cover48 _ (Or.inr rfl) _ size
    · exact cover47 _ (Or.inr rfl) _ size
    · exact cover46 _ (Or.inr rfl) _ size
    · exact cover45 _ (Or.inr rfl) _ size
    · exact cover44 _ (Or.inr rfl) _ size
    · exact cover43 _ (Or.inr rfl) _ size
    · exact cover42 _ (Or.inr rfl) _ size
    · exact cover41 _ (Or.inr rfl) _ size
    · exact cover40 _ (Or.inr rfl) _ size
    · exact cover39 _ (Or.inr rfl) _ size
    · exact cover38 _ (Or.inr rfl) _ size
    · exact cover37 _ (Or.inr rfl) _ size
    · exact cover36 _ (Or.inr rfl) _ size
    · exact cover35 _ (Or.inr rfl) _ size
    · exact cover34 _ (Or.inr rfl) _ size
    · exact cover33 _ (Or.inr rfl) _ size
    · exact cover32 _ (Or.inr rfl) _ size
    · exact cover31 _ (Or.inr rfl) _ size
    · exact cover30 _ (Or.inr rfl) _ size
    · exact cover29 _ (Or.inr rfl) _ size
    · exact cover28 _ (Or.inr rfl) _ size
    · exact cover27 _ (Or.inr rfl) _ size
    · exact cover26 _ (Or.inr rfl) _ size
    · exact cover25 _ (Or.inr rfl) _ size
    · exact cover24 _ (Or.inr rfl) _ size
    · exact cover23 _ (Or.inr rfl) _ size
    · exact cover22 _ (Or.inr rfl) _ size
    · exact cover21 _ (Or.inr rfl) _ size
    · exact cover20 _ (Or.inr rfl) _ size
    · exact cover19 _ (Or.inr rfl) _ size
    · exact cover18 _ (Or.inr rfl) _ size
    · exact cover17 _ (Or.inr rfl) _ size
    · exact cover16 _ (Or.inr rfl) _ size
    · exact cover15 _ (Or.inr rfl) _ size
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
end Orders8
