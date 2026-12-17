import Small64x21311
import Small64x19086
import Small64x18448
import Small64x33350
import Small64x18234
import Small64x49695
import Small64x13693
import Small64x39855
import Small64x40180
import Small64x67998
import Small64x29190
import Small64x26844
import Small64x20721
import Small64x30298
import Small64x35935
import Small64x52888
import Small64x50029
import Small64x22576
import Small64x78393
import Small64x19431
import Small64x152076
import Small64x30235
import Small64x23936
import Small64x21364
import Small64x24342
import Small64x56475
import Small64x73768
import Small64x148346
import Small64x31737
import Small64x21377
import Small64x58853
import Small64x58997
import Small64x120240
import Small64x88347
import Small64x33232
import Small64x33938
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

/-! All 36 orders at reference length 7, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Orders7

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 5) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 5),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 492 (twice F.unit)

theorem useOrder {d e : Second.Split 5} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 5) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,len,p,(same_iff d e).mpr a,walk,hw⟩

def rep0 : Second.Split 5 := ⟨0,0,0,2,3,5,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 5) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x21311.split) (F:=Small64x21311.frame) (T:=21732) ?_
      ⟨Small64x21311.rule, rfl, Small64x21311.primitive, Small64x21311.aligned, Small64x21311.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound00.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 5 := ⟨0,0,1,2,3,4,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 5) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x19086.split) (F:=Small64x19086.frame) (T:=19549) ?_
      ⟨Small64x19086.rule, rfl, Small64x19086.primitive, Small64x19086.aligned, Small64x19086.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound01.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 5 := ⟨0,0,2,2,3,3,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 5) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x18448.split) (F:=Small64x18448.frame) (T:=18903) ?_
      ⟨Small64x18448.rule, rfl, Small64x18448.primitive, Small64x18448.aligned, Small64x18448.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound02.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 5 := ⟨0,0,3,2,3,2,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 5) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x33350.split) (F:=Small64x33350.frame) (T:=33699) ?_
      ⟨Small64x33350.rule, rfl, Small64x33350.primitive, Small64x33350.aligned, Small64x33350.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound03.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 5 := ⟨0,0,4,2,3,1,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 5) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x18234.split) (F:=Small64x18234.frame) (T:=18587) ?_
      ⟨Small64x18234.rule, rfl, Small64x18234.primitive, Small64x18234.aligned, Small64x18234.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound04.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 5 := ⟨0,0,5,2,3,0,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 5) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x49695.split) (F:=Small64x49695.frame) (T:=50116) ?_
      ⟨Small64x49695.rule, rfl, Small64x49695.primitive, Small64x49695.aligned, Small64x49695.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound05.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 5 := ⟨0,1,0,2,2,5,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 5) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x13693.split) (F:=Small64x13693.frame) (T:=14074) ?_
      ⟨Small64x13693.rule, rfl, Small64x13693.primitive, Small64x13693.aligned, Small64x13693.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound06.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 5 := ⟨0,1,1,2,2,4,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 5) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x39855.split) (F:=Small64x39855.frame) (T:=40213) ?_
      ⟨Small64x39855.rule, rfl, Small64x39855.primitive, Small64x39855.aligned, Small64x39855.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound07.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 5 := ⟨0,1,2,2,2,3,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 5) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x40180.split) (F:=Small64x40180.frame) (T:=40562) ?_
      ⟨Small64x40180.rule, rfl, Small64x40180.primitive, Small64x40180.aligned, Small64x40180.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound08.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 5 := ⟨0,1,3,2,2,2,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 5) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x67998.split) (F:=Small64x67998.frame) (T:=68353) ?_
      ⟨Small64x67998.rule, rfl, Small64x67998.primitive, Small64x67998.aligned, Small64x67998.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound09.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 5 := ⟨0,1,4,2,2,1,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 5) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x29190.split) (F:=Small64x29190.frame) (T:=29550) ?_
      ⟨Small64x29190.rule, rfl, Small64x29190.primitive, Small64x29190.aligned, Small64x29190.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound10.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 5 := ⟨0,1,5,2,2,0,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 5) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x26844.split) (F:=Small64x26844.frame) (T:=27217) ?_
      ⟨Small64x26844.rule, rfl, Small64x26844.primitive, Small64x26844.aligned, Small64x26844.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound11.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 5 := ⟨0,2,0,2,1,5,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 5) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x20721.split) (F:=Small64x20721.frame) (T:=21091) ?_
      ⟨Small64x20721.rule, rfl, Small64x20721.primitive, Small64x20721.aligned, Small64x20721.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound12.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 5 := ⟨0,2,1,2,1,4,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 5) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x30298.split) (F:=Small64x30298.frame) (T:=30753) ?_
      ⟨Small64x30298.rule, rfl, Small64x30298.primitive, Small64x30298.aligned, Small64x30298.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound13.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 5 := ⟨0,2,2,2,1,3,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 5) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x35935.split) (F:=Small64x35935.frame) (T:=36356) ?_
      ⟨Small64x35935.rule, rfl, Small64x35935.primitive, Small64x35935.aligned, Small64x35935.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound14.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep15 : Second.Split 5 := ⟨0,2,3,2,1,2,rfl,rfl,rfl⟩

theorem cover15 (d : Second.Split 5) (h : d = rep15 ∨ d = rep15.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x52888.split) (F:=Small64x52888.frame) (T:=53285) ?_
      ⟨Small64x52888.rule, rfl, Small64x52888.primitive, Small64x52888.aligned, Small64x52888.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound15.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep16 : Second.Split 5 := ⟨0,2,4,2,1,1,rfl,rfl,rfl⟩

theorem cover16 (d : Second.Split 5) (h : d = rep16 ∨ d = rep16.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x50029.split) (F:=Small64x50029.frame) (T:=50450) ?_
      ⟨Small64x50029.rule, rfl, Small64x50029.primitive, Small64x50029.aligned, Small64x50029.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound16.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep17 : Second.Split 5 := ⟨0,2,5,2,1,0,rfl,rfl,rfl⟩

theorem cover17 (d : Second.Split 5) (h : d = rep17 ∨ d = rep17.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x22576.split) (F:=Small64x22576.frame) (T:=22949) ?_
      ⟨Small64x22576.rule, rfl, Small64x22576.primitive, Small64x22576.aligned, Small64x22576.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound17.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep18 : Second.Split 5 := ⟨0,3,0,2,0,5,rfl,rfl,rfl⟩

theorem cover18 (d : Second.Split 5) (h : d = rep18 ∨ d = rep18.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x78393.split) (F:=Small64x78393.frame) (T:=78853) ?_
      ⟨Small64x78393.rule, rfl, Small64x78393.primitive, Small64x78393.aligned, Small64x78393.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound18.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep19 : Second.Split 5 := ⟨0,3,1,2,0,4,rfl,rfl,rfl⟩

theorem cover19 (d : Second.Split 5) (h : d = rep19 ∨ d = rep19.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x19431.split) (F:=Small64x19431.frame) (T:=19816) ?_
      ⟨Small64x19431.rule, rfl, Small64x19431.primitive, Small64x19431.aligned, Small64x19431.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound19.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep20 : Second.Split 5 := ⟨0,3,2,2,0,3,rfl,rfl,rfl⟩

theorem cover20 (d : Second.Split 5) (h : d = rep20 ∨ d = rep20.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x152076.split) (F:=Small64x152076.frame) (T:=152195) ?_
      ⟨Small64x152076.rule, rfl, Small64x152076.primitive, Small64x152076.aligned, Small64x152076.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound20.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep21 : Second.Split 5 := ⟨0,3,3,2,0,2,rfl,rfl,rfl⟩

theorem cover21 (d : Second.Split 5) (h : d = rep21 ∨ d = rep21.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x30235.split) (F:=Small64x30235.frame) (T:=30354) ?_
      ⟨Small64x30235.rule, rfl, Small64x30235.primitive, Small64x30235.aligned, Small64x30235.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound21.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep22 : Second.Split 5 := ⟨0,3,4,2,0,1,rfl,rfl,rfl⟩

theorem cover22 (d : Second.Split 5) (h : d = rep22 ∨ d = rep22.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x23936.split) (F:=Small64x23936.frame) (T:=24321) ?_
      ⟨Small64x23936.rule, rfl, Small64x23936.primitive, Small64x23936.aligned, Small64x23936.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound22.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep23 : Second.Split 5 := ⟨0,3,5,2,0,0,rfl,rfl,rfl⟩

theorem cover23 (d : Second.Split 5) (h : d = rep23 ∨ d = rep23.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x21364.split) (F:=Small64x21364.frame) (T:=21785) ?_
      ⟨Small64x21364.rule, rfl, Small64x21364.primitive, Small64x21364.aligned, Small64x21364.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound23.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep24 : Second.Split 5 := ⟨1,0,0,1,3,5,rfl,rfl,rfl⟩

theorem cover24 (d : Second.Split 5) (h : d = rep24 ∨ d = rep24.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x24342.split) (F:=Small64x24342.frame) (T:=24699) ?_
      ⟨Small64x24342.rule, rfl, Small64x24342.primitive, Small64x24342.aligned, Small64x24342.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound24.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep25 : Second.Split 5 := ⟨1,0,1,1,3,4,rfl,rfl,rfl⟩

theorem cover25 (d : Second.Split 5) (h : d = rep25 ∨ d = rep25.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x56475.split) (F:=Small64x56475.frame) (T:=56852) ?_
      ⟨Small64x56475.rule, rfl, Small64x56475.primitive, Small64x56475.aligned, Small64x56475.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound25.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep26 : Second.Split 5 := ⟨1,0,2,1,3,3,rfl,rfl,rfl⟩

theorem cover26 (d : Second.Split 5) (h : d = rep26 ∨ d = rep26.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x73768.split) (F:=Small64x73768.frame) (T:=74223) ?_
      ⟨Small64x73768.rule, rfl, Small64x73768.primitive, Small64x73768.aligned, Small64x73768.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound26.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep27 : Second.Split 5 := ⟨1,0,3,1,3,2,rfl,rfl,rfl⟩

theorem cover27 (d : Second.Split 5) (h : d = rep27 ∨ d = rep27.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x148346.split) (F:=Small64x148346.frame) (T:=148725) ?_
      ⟨Small64x148346.rule, rfl, Small64x148346.primitive, Small64x148346.aligned, Small64x148346.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound27.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep28 : Second.Split 5 := ⟨1,0,4,1,3,1,rfl,rfl,rfl⟩

theorem cover28 (d : Second.Split 5) (h : d = rep28 ∨ d = rep28.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x31737.split) (F:=Small64x31737.frame) (T:=32094) ?_
      ⟨Small64x31737.rule, rfl, Small64x31737.primitive, Small64x31737.aligned, Small64x31737.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound28.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep29 : Second.Split 5 := ⟨1,0,5,1,3,0,rfl,rfl,rfl⟩

theorem cover29 (d : Second.Split 5) (h : d = rep29 ∨ d = rep29.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x21377.split) (F:=Small64x21377.frame) (T:=21774) ?_
      ⟨Small64x21377.rule, rfl, Small64x21377.primitive, Small64x21377.aligned, Small64x21377.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound29.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep30 : Second.Split 5 := ⟨1,1,0,1,2,5,rfl,rfl,rfl⟩

theorem cover30 (d : Second.Split 5) (h : d = rep30 ∨ d = rep30.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x58853.split) (F:=Small64x58853.frame) (T:=59224) ?_
      ⟨Small64x58853.rule, rfl, Small64x58853.primitive, Small64x58853.aligned, Small64x58853.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound30.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep31 : Second.Split 5 := ⟨1,1,1,1,2,4,rfl,rfl,rfl⟩

theorem cover31 (d : Second.Split 5) (h : d = rep31 ∨ d = rep31.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x58997.split) (F:=Small64x58997.frame) (T:=59120) ?_
      ⟨Small64x58997.rule, rfl, Small64x58997.primitive, Small64x58997.aligned, Small64x58997.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound31.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep32 : Second.Split 5 := ⟨1,1,2,1,2,3,rfl,rfl,rfl⟩

theorem cover32 (d : Second.Split 5) (h : d = rep32 ∨ d = rep32.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x120240.split) (F:=Small64x120240.frame) (T:=120367) ?_
      ⟨Small64x120240.rule, rfl, Small64x120240.primitive, Small64x120240.aligned, Small64x120240.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound32.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep33 : Second.Split 5 := ⟨1,1,3,1,2,2,rfl,rfl,rfl⟩

theorem cover33 (d : Second.Split 5) (h : d = rep33 ∨ d = rep33.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x88347.split) (F:=Small64x88347.frame) (T:=88710) ?_
      ⟨Small64x88347.rule, rfl, Small64x88347.primitive, Small64x88347.aligned, Small64x88347.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound33.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep34 : Second.Split 5 := ⟨1,1,4,1,2,1,rfl,rfl,rfl⟩

theorem cover34 (d : Second.Split 5) (h : d = rep34 ∨ d = rep34.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x33232.split) (F:=Small64x33232.frame) (T:=33608) ?_
      ⟨Small64x33232.rule, rfl, Small64x33232.primitive, Small64x33232.aligned, Small64x33232.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound34.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep35 : Second.Split 5 := ⟨1,1,5,1,2,0,rfl,rfl,rfl⟩

theorem cover35 (d : Second.Split 5) (h : d = rep35 ∨ d = rep35.flip)
    (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small64x33938.split) (F:=Small64x33938.frame) (T:=34308) ?_
      ⟨Small64x33938.rule, rfl, Small64x33938.primitive, Small64x33938.aligned, Small64x33938.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound35.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 5) (M : Nat) (size : M = 64 ∨ 134 ≤ M) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=2-a := by omega
    have b1 : B=3-b := by omega
    have c1 : C=5-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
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
end Orders7
