import OneGate
import Small82x10964
import Small82x14245
import Small82x11690
import Small82x65144
import Small82x56058
import Small82x19546
import Small82x43929
import Small82x14410
import Small82x12698
import Small82x45423
import Small82x20921
import Small82x24112
import Small82x23362
import Small82x42660
import Small82x33572
import Small82x12121
import Small82x35651
import Small82x11697
import Small82x19198
import Small82x54900
import Small82x89370
import Small82x20404
import Small82x57591
import Small82x32540
import Small82x13070
import Small82x12313
import Small82x18364
import Small82x32772
import Small82x34477
import Small82x31826
import Small82x47563
import Small82x22506
import Small82x41532
import Small82x34784
import Small82x60402
import Small82x42586
import Small82x25110
import Small82x47323
import Small82x41346
import Small82x13090
import Small82x14904
import Small82x15105
import Small82x36032
import Small82x32155
import Small82x32898
import Small82x28266
import Small82x20797
import Small82x15646
import Small82x50431
import Small82x51712
import Small82x30058
import Small82x28687
import Small82x15984
import Small82x27750
import Small82x29706
import Small82x53971
import Small82x10454
import Small82x31870
import Small82x36465
import Small82x43474
import Small82x44709
import Small82x28501
import Small82x21634
import Small82x16173
import Small82x28665
import Small82x20409
import Small82x17942
import Small82x51674
import Small82x15928
import Small82x33362
import Small82x25307
import Small82x39307
import Small82x22220
import Small82x32609
import Small82x37230
import Small82x18392
import Small82x28868
import Small82x37456
import Small82x54164
import Small82x35466
import Small82x16169
import Small82x19887
import Small82x17016
import Small82x18388
import Small82x20095
import Small82x27994
import Small82x46975
import Small82x28880
import Small82x34184
import Small82x35014
import Small82x17369
import Small82x33264
import Small82x35354
import Small82x14238
import Small82x12713
import Small82x25362
import Small82x15475
import Small82x11659
import Small82x20593
import Small82x42681
import Small82x29822
import Small82x20292
import Small82x15452
import Small82x18710
import Small82x11926
import Small82x17979
import Small82x66685
import Small82x34573
import Small82x21724
import Small82x34175
import Small82x19040
import Small82x23110
import Small82x12940
import Small82x10092
import Small82x45916
import Small82x29720
import Small82x37420
import Small82x34322
import Small82x21745
import Small82x14748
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
import Bound70
import Bound71
import Bound72
import Bound73
import Bound74
import Bound75
import Bound76
import Bound77
import Bound78
import Bound79
import Bound80
import Bound81
import Bound82
import Bound83
import Bound84
import Bound85
import Bound86
import Bound87
import Bound88
import Bound89
import Bound90
import Bound91
import Bound92
import Bound93
import Bound94
import Bound95
import Bound96
import Bound97
import Bound98
import Bound99
import Bound100
import Bound101
import Bound102
import Bound103
import Bound104
import Bound105
import Bound106
import Bound107
import Bound108
import Bound109
import Bound110
import Bound111
import Bound112
import Bound113
import Bound114
import Bound115
import Bound116
import Bound117
import Bound118
import Bound119

/-! All 120 orders at reference length 9, including either initial phase. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Direct9

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 7) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame),
    v.turns.length = M ∧ Primitive v ∧ RawEntry v d T F ∧
    AlignedWalk v d T F ∧ Highway (fun i => orbit v (T+i)) 652 (twice F.unit)

theorem useOrder {d e : Second.Split 7} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 7) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,len,p,walk,hw⟩ := b
  have h : ∃ j G, AlignedWalk v d j G := by
    rcases a with rfl | rfl
    · exact ⟨_,_,walk⟩
    · exact ⟨_,_,Peel.change_phase walk⟩
  obtain ⟨j,G,h⟩ := h
  obtain ⟨_,r⟩ := attained h
  exact ⟨v,_,_,len,p,r,Reachability.realised r.lift h.compatible,Lift.carried r.lift h.compatible⟩

def rep0 : Second.Split 7 := ⟨0,0,0,4,5,7,rfl,rfl,rfl⟩

theorem cover0 (d : Second.Split 7) (h : d = rep0 ∨ d = rep0.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x10964.split) (F:=Small82x10964.frame) (T:=11139) ?_
      ⟨Small82x10964.rule, rfl, Small82x10964.primitive, Small82x10964.aligned, Small82x10964.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound00.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep1 : Second.Split 7 := ⟨0,0,1,4,5,6,rfl,rfl,rfl⟩

theorem cover1 (d : Second.Split 7) (h : d = rep1 ∨ d = rep1.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x14245.split) (F:=Small82x14245.frame) (T:=14428) ?_
      ⟨Small82x14245.rule, rfl, Small82x14245.primitive, Small82x14245.aligned, Small82x14245.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound01.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep2 : Second.Split 7 := ⟨0,0,2,4,5,5,rfl,rfl,rfl⟩

theorem cover2 (d : Second.Split 7) (h : d = rep2 ∨ d = rep2.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x11690.split) (F:=Small82x11690.frame) (T:=11849) ?_
      ⟨Small82x11690.rule, rfl, Small82x11690.primitive, Small82x11690.aligned, Small82x11690.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound02.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep3 : Second.Split 7 := ⟨0,0,3,4,5,4,rfl,rfl,rfl⟩

theorem cover3 (d : Second.Split 7) (h : d = rep3 ∨ d = rep3.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x65144.split) (F:=Small82x65144.frame) (T:=65709) ?_
      ⟨Small82x65144.rule, rfl, Small82x65144.primitive, Small82x65144.aligned, Small82x65144.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound03.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep4 : Second.Split 7 := ⟨0,0,4,4,5,3,rfl,rfl,rfl⟩

theorem cover4 (d : Second.Split 7) (h : d = rep4 ∨ d = rep4.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x56058.split) (F:=Small82x56058.frame) (T:=56265) ?_
      ⟨Small82x56058.rule, rfl, Small82x56058.primitive, Small82x56058.aligned, Small82x56058.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound04.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep5 : Second.Split 7 := ⟨0,0,5,4,5,2,rfl,rfl,rfl⟩

theorem cover5 (d : Second.Split 7) (h : d = rep5 ∨ d = rep5.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x19546.split) (F:=Small82x19546.frame) (T:=20111) ?_
      ⟨Small82x19546.rule, rfl, Small82x19546.primitive, Small82x19546.aligned, Small82x19546.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound05.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep6 : Second.Split 7 := ⟨0,0,6,4,5,1,rfl,rfl,rfl⟩

theorem cover6 (d : Second.Split 7) (h : d = rep6 ∨ d = rep6.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x43929.split) (F:=Small82x43929.frame) (T:=44114) ?_
      ⟨Small82x43929.rule, rfl, Small82x43929.primitive, Small82x43929.aligned, Small82x43929.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound06.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep7 : Second.Split 7 := ⟨0,0,7,4,5,0,rfl,rfl,rfl⟩

theorem cover7 (d : Second.Split 7) (h : d = rep7 ∨ d = rep7.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x14410.split) (F:=Small82x14410.frame) (T:=14935) ?_
      ⟨Small82x14410.rule, rfl, Small82x14410.primitive, Small82x14410.aligned, Small82x14410.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound07.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep8 : Second.Split 7 := ⟨0,1,0,4,4,7,rfl,rfl,rfl⟩

theorem cover8 (d : Second.Split 7) (h : d = rep8 ∨ d = rep8.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x12698.split) (F:=Small82x12698.frame) (T:=13163) ?_
      ⟨Small82x12698.rule, rfl, Small82x12698.primitive, Small82x12698.aligned, Small82x12698.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound08.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep9 : Second.Split 7 := ⟨0,1,1,4,4,6,rfl,rfl,rfl⟩

theorem cover9 (d : Second.Split 7) (h : d = rep9 ∨ d = rep9.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x45423.split) (F:=Small82x45423.frame) (T:=45882) ?_
      ⟨Small82x45423.rule, rfl, Small82x45423.primitive, Small82x45423.aligned, Small82x45423.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound09.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep10 : Second.Split 7 := ⟨0,1,2,4,4,5,rfl,rfl,rfl⟩

theorem cover10 (d : Second.Split 7) (h : d = rep10 ∨ d = rep10.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20921.split) (F:=Small82x20921.frame) (T:=21380) ?_
      ⟨Small82x20921.rule, rfl, Small82x20921.primitive, Small82x20921.aligned, Small82x20921.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound10.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep11 : Second.Split 7 := ⟨0,1,3,4,4,4,rfl,rfl,rfl⟩

theorem cover11 (d : Second.Split 7) (h : d = rep11 ∨ d = rep11.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x24112.split) (F:=Small82x24112.frame) (T:=24577) ?_
      ⟨Small82x24112.rule, rfl, Small82x24112.primitive, Small82x24112.aligned, Small82x24112.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound11.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep12 : Second.Split 7 := ⟨0,1,4,4,4,3,rfl,rfl,rfl⟩

theorem cover12 (d : Second.Split 7) (h : d = rep12 ∨ d = rep12.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x23362.split) (F:=Small82x23362.frame) (T:=23927) ?_
      ⟨Small82x23362.rule, rfl, Small82x23362.primitive, Small82x23362.aligned, Small82x23362.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound12.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep13 : Second.Split 7 := ⟨0,1,5,4,4,2,rfl,rfl,rfl⟩

theorem cover13 (d : Second.Split 7) (h : d = rep13 ∨ d = rep13.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x42660.split) (F:=Small82x42660.frame) (T:=43225) ?_
      ⟨Small82x42660.rule, rfl, Small82x42660.primitive, Small82x42660.aligned, Small82x42660.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound13.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep14 : Second.Split 7 := ⟨0,1,6,4,4,1,rfl,rfl,rfl⟩

theorem cover14 (d : Second.Split 7) (h : d = rep14 ∨ d = rep14.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x33572.split) (F:=Small82x33572.frame) (T:=33715) ?_
      ⟨Small82x33572.rule, rfl, Small82x33572.primitive, Small82x33572.aligned, Small82x33572.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound14.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep15 : Second.Split 7 := ⟨0,1,7,4,4,0,rfl,rfl,rfl⟩

theorem cover15 (d : Second.Split 7) (h : d = rep15 ∨ d = rep15.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x12121.split) (F:=Small82x12121.frame) (T:=12582) ?_
      ⟨Small82x12121.rule, rfl, Small82x12121.primitive, Small82x12121.aligned, Small82x12121.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound15.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep16 : Second.Split 7 := ⟨0,2,0,4,3,7,rfl,rfl,rfl⟩

theorem cover16 (d : Second.Split 7) (h : d = rep16 ∨ d = rep16.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x35651.split) (F:=Small82x35651.frame) (T:=36148) ?_
      ⟨Small82x35651.rule, rfl, Small82x35651.primitive, Small82x35651.aligned, Small82x35651.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound16.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep17 : Second.Split 7 := ⟨0,2,1,4,3,6,rfl,rfl,rfl⟩

theorem cover17 (d : Second.Split 7) (h : d = rep17 ∨ d = rep17.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x11697.split) (F:=Small82x11697.frame) (T:=11896) ?_
      ⟨Small82x11697.rule, rfl, Small82x11697.primitive, Small82x11697.aligned, Small82x11697.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound17.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep18 : Second.Split 7 := ⟨0,2,2,4,3,5,rfl,rfl,rfl⟩

theorem cover18 (d : Second.Split 7) (h : d = rep18 ∨ d = rep18.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x19198.split) (F:=Small82x19198.frame) (T:=19707) ?_
      ⟨Small82x19198.rule, rfl, Small82x19198.primitive, Small82x19198.aligned, Small82x19198.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound18.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep19 : Second.Split 7 := ⟨0,2,3,4,3,4,rfl,rfl,rfl⟩

theorem cover19 (d : Second.Split 7) (h : d = rep19 ∨ d = rep19.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x54900.split) (F:=Small82x54900.frame) (T:=55395) ?_
      ⟨Small82x54900.rule, rfl, Small82x54900.primitive, Small82x54900.aligned, Small82x54900.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound19.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep20 : Second.Split 7 := ⟨0,2,4,4,3,3,rfl,rfl,rfl⟩

theorem cover20 (d : Second.Split 7) (h : d = rep20 ∨ d = rep20.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x89370.split) (F:=Small82x89370.frame) (T:=89993) ?_
      ⟨Small82x89370.rule, rfl, Small82x89370.primitive, Small82x89370.aligned, Small82x89370.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound20.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep21 : Second.Split 7 := ⟨0,2,5,4,3,2,rfl,rfl,rfl⟩

theorem cover21 (d : Second.Split 7) (h : d = rep21 ∨ d = rep21.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20404.split) (F:=Small82x20404.frame) (T:=20969) ?_
      ⟨Small82x20404.rule, rfl, Small82x20404.primitive, Small82x20404.aligned, Small82x20404.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound21.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep22 : Second.Split 7 := ⟨0,2,6,4,3,1,rfl,rfl,rfl⟩

theorem cover22 (d : Second.Split 7) (h : d = rep22 ∨ d = rep22.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x57591.split) (F:=Small82x57591.frame) (T:=58124) ?_
      ⟨Small82x57591.rule, rfl, Small82x57591.primitive, Small82x57591.aligned, Small82x57591.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound22.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep23 : Second.Split 7 := ⟨0,2,7,4,3,0,rfl,rfl,rfl⟩

theorem cover23 (d : Second.Split 7) (h : d = rep23 ∨ d = rep23.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x32540.split) (F:=Small82x32540.frame) (T:=33105) ?_
      ⟨Small82x32540.rule, rfl, Small82x32540.primitive, Small82x32540.aligned, Small82x32540.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound23.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep24 : Second.Split 7 := ⟨0,3,0,4,2,7,rfl,rfl,rfl⟩

theorem cover24 (d : Second.Split 7) (h : d = rep24 ∨ d = rep24.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x13070.split) (F:=Small82x13070.frame) (T:=13239) ?_
      ⟨Small82x13070.rule, rfl, Small82x13070.primitive, Small82x13070.aligned, Small82x13070.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound24.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep25 : Second.Split 7 := ⟨0,3,1,4,2,6,rfl,rfl,rfl⟩

theorem cover25 (d : Second.Split 7) (h : d = rep25 ∨ d = rep25.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x12313.split) (F:=Small82x12313.frame) (T:=12878) ?_
      ⟨Small82x12313.rule, rfl, Small82x12313.primitive, Small82x12313.aligned, Small82x12313.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound25.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep26 : Second.Split 7 := ⟨0,3,2,4,2,5,rfl,rfl,rfl⟩

theorem cover26 (d : Second.Split 7) (h : d = rep26 ∨ d = rep26.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x18364.split) (F:=Small82x18364.frame) (T:=18865) ?_
      ⟨Small82x18364.rule, rfl, Small82x18364.primitive, Small82x18364.aligned, Small82x18364.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound26.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep27 : Second.Split 7 := ⟨0,3,3,4,2,4,rfl,rfl,rfl⟩

theorem cover27 (d : Second.Split 7) (h : d = rep27 ∨ d = rep27.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x32772.split) (F:=Small82x32772.frame) (T:=33337) ?_
      ⟨Small82x32772.rule, rfl, Small82x32772.primitive, Small82x32772.aligned, Small82x32772.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound27.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep28 : Second.Split 7 := ⟨0,3,4,4,2,3,rfl,rfl,rfl⟩

theorem cover28 (d : Second.Split 7) (h : d = rep28 ∨ d = rep28.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34477.split) (F:=Small82x34477.frame) (T:=35042) ?_
      ⟨Small82x34477.rule, rfl, Small82x34477.primitive, Small82x34477.aligned, Small82x34477.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound28.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep29 : Second.Split 7 := ⟨0,3,5,4,2,2,rfl,rfl,rfl⟩

theorem cover29 (d : Second.Split 7) (h : d = rep29 ∨ d = rep29.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x31826.split) (F:=Small82x31826.frame) (T:=32391) ?_
      ⟨Small82x31826.rule, rfl, Small82x31826.primitive, Small82x31826.aligned, Small82x31826.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound29.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep30 : Second.Split 7 := ⟨0,3,6,4,2,1,rfl,rfl,rfl⟩

theorem cover30 (d : Second.Split 7) (h : d = rep30 ∨ d = rep30.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x47563.split) (F:=Small82x47563.frame) (T:=48064) ?_
      ⟨Small82x47563.rule, rfl, Small82x47563.primitive, Small82x47563.aligned, Small82x47563.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound30.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep31 : Second.Split 7 := ⟨0,3,7,4,2,0,rfl,rfl,rfl⟩

theorem cover31 (d : Second.Split 7) (h : d = rep31 ∨ d = rep31.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x22506.split) (F:=Small82x22506.frame) (T:=22983) ?_
      ⟨Small82x22506.rule, rfl, Small82x22506.primitive, Small82x22506.aligned, Small82x22506.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound31.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep32 : Second.Split 7 := ⟨0,4,0,4,1,7,rfl,rfl,rfl⟩

theorem cover32 (d : Second.Split 7) (h : d = rep32 ∨ d = rep32.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x41532.split) (F:=Small82x41532.frame) (T:=42040) ?_
      ⟨Small82x41532.rule, rfl, Small82x41532.primitive, Small82x41532.aligned, Small82x41532.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound32.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep33 : Second.Split 7 := ⟨0,4,1,4,1,6,rfl,rfl,rfl⟩

theorem cover33 (d : Second.Split 7) (h : d = rep33 ∨ d = rep33.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34784.split) (F:=Small82x34784.frame) (T:=34927) ?_
      ⟨Small82x34784.rule, rfl, Small82x34784.primitive, Small82x34784.aligned, Small82x34784.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound33.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep34 : Second.Split 7 := ⟨0,4,2,4,1,5,rfl,rfl,rfl⟩

theorem cover34 (d : Second.Split 7) (h : d = rep34 ∨ d = rep34.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x60402.split) (F:=Small82x60402.frame) (T:=60885) ?_
      ⟨Small82x60402.rule, rfl, Small82x60402.primitive, Small82x60402.aligned, Small82x60402.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound34.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep35 : Second.Split 7 := ⟨0,4,3,4,1,4,rfl,rfl,rfl⟩

theorem cover35 (d : Second.Split 7) (h : d = rep35 ∨ d = rep35.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x42586.split) (F:=Small82x42586.frame) (T:=43079) ?_
      ⟨Small82x42586.rule, rfl, Small82x42586.primitive, Small82x42586.aligned, Small82x42586.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound35.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep36 : Second.Split 7 := ⟨0,4,4,4,1,3,rfl,rfl,rfl⟩

theorem cover36 (d : Second.Split 7) (h : d = rep36 ∨ d = rep36.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x25110.split) (F:=Small82x25110.frame) (T:=25675) ?_
      ⟨Small82x25110.rule, rfl, Small82x25110.primitive, Small82x25110.aligned, Small82x25110.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound36.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep37 : Second.Split 7 := ⟨0,4,5,4,1,2,rfl,rfl,rfl⟩

theorem cover37 (d : Second.Split 7) (h : d = rep37 ∨ d = rep37.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x47323.split) (F:=Small82x47323.frame) (T:=47817) ?_
      ⟨Small82x47323.rule, rfl, Small82x47323.primitive, Small82x47323.aligned, Small82x47323.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound37.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep38 : Second.Split 7 := ⟨0,4,6,4,1,1,rfl,rfl,rfl⟩

theorem cover38 (d : Second.Split 7) (h : d = rep38 ∨ d = rep38.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x41346.split) (F:=Small82x41346.frame) (T:=41601) ?_
      ⟨Small82x41346.rule, rfl, Small82x41346.primitive, Small82x41346.aligned, Small82x41346.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound38.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep39 : Second.Split 7 := ⟨0,4,7,4,1,0,rfl,rfl,rfl⟩

theorem cover39 (d : Second.Split 7) (h : d = rep39 ∨ d = rep39.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x13090.split) (F:=Small82x13090.frame) (T:=13655) ?_
      ⟨Small82x13090.rule, rfl, Small82x13090.primitive, Small82x13090.aligned, Small82x13090.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound39.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep40 : Second.Split 7 := ⟨0,5,0,4,0,7,rfl,rfl,rfl⟩

theorem cover40 (d : Second.Split 7) (h : d = rep40 ∨ d = rep40.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x14904.split) (F:=Small82x14904.frame) (T:=15527) ?_
      ⟨Small82x14904.rule, rfl, Small82x14904.primitive, Small82x14904.aligned, Small82x14904.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound40.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep41 : Second.Split 7 := ⟨0,5,1,4,0,6,rfl,rfl,rfl⟩

theorem cover41 (d : Second.Split 7) (h : d = rep41 ∨ d = rep41.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15105.split) (F:=Small82x15105.frame) (T:=15328) ?_
      ⟨Small82x15105.rule, rfl, Small82x15105.primitive, Small82x15105.aligned, Small82x15105.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound41.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep42 : Second.Split 7 := ⟨0,5,2,4,0,5,rfl,rfl,rfl⟩

theorem cover42 (d : Second.Split 7) (h : d = rep42 ∨ d = rep42.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x36032.split) (F:=Small82x36032.frame) (T:=36515) ?_
      ⟨Small82x36032.rule, rfl, Small82x36032.primitive, Small82x36032.aligned, Small82x36032.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound42.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep43 : Second.Split 7 := ⟨0,5,3,4,0,4,rfl,rfl,rfl⟩

theorem cover43 (d : Second.Split 7) (h : d = rep43 ∨ d = rep43.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x32155.split) (F:=Small82x32155.frame) (T:=32951) ?_
      ⟨Small82x32155.rule, rfl, Small82x32155.primitive, Small82x32155.aligned, Small82x32155.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound43.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep44 : Second.Split 7 := ⟨0,5,4,4,0,3,rfl,rfl,rfl⟩

theorem cover44 (d : Second.Split 7) (h : d = rep44 ∨ d = rep44.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x32898.split) (F:=Small82x32898.frame) (T:=33065) ?_
      ⟨Small82x32898.rule, rfl, Small82x32898.primitive, Small82x32898.aligned, Small82x32898.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound44.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep45 : Second.Split 7 := ⟨0,5,5,4,0,2,rfl,rfl,rfl⟩

theorem cover45 (d : Second.Split 7) (h : d = rep45 ∨ d = rep45.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28266.split) (F:=Small82x28266.frame) (T:=28751) ?_
      ⟨Small82x28266.rule, rfl, Small82x28266.primitive, Small82x28266.aligned, Small82x28266.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound45.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep46 : Second.Split 7 := ⟨0,5,6,4,0,1,rfl,rfl,rfl⟩

theorem cover46 (d : Second.Split 7) (h : d = rep46 ∨ d = rep46.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20797.split) (F:=Small82x20797.frame) (T:=21060) ?_
      ⟨Small82x20797.rule, rfl, Small82x20797.primitive, Small82x20797.aligned, Small82x20797.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound46.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep47 : Second.Split 7 := ⟨0,5,7,4,0,0,rfl,rfl,rfl⟩

theorem cover47 (d : Second.Split 7) (h : d = rep47 ∨ d = rep47.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15646.split) (F:=Small82x15646.frame) (T:=16131) ?_
      ⟨Small82x15646.rule, rfl, Small82x15646.primitive, Small82x15646.aligned, Small82x15646.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound47.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep48 : Second.Split 7 := ⟨1,0,0,3,5,7,rfl,rfl,rfl⟩

theorem cover48 (d : Second.Split 7) (h : d = rep48 ∨ d = rep48.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x50431.split) (F:=Small82x50431.frame) (T:=50900) ?_
      ⟨Small82x50431.rule, rfl, Small82x50431.primitive, Small82x50431.aligned, Small82x50431.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound48.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep49 : Second.Split 7 := ⟨1,0,1,3,5,6,rfl,rfl,rfl⟩

theorem cover49 (d : Second.Split 7) (h : d = rep49 ∨ d = rep49.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x51712.split) (F:=Small82x51712.frame) (T:=52192) ?_
      ⟨Small82x51712.rule, rfl, Small82x51712.primitive, Small82x51712.aligned, Small82x51712.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound49.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep50 : Second.Split 7 := ⟨1,0,2,3,5,5,rfl,rfl,rfl⟩

theorem cover50 (d : Second.Split 7) (h : d = rep50 ∨ d = rep50.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x30058.split) (F:=Small82x30058.frame) (T:=30518) ?_
      ⟨Small82x30058.rule, rfl, Small82x30058.primitive, Small82x30058.aligned, Small82x30058.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound50.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep51 : Second.Split 7 := ⟨1,0,3,3,5,4,rfl,rfl,rfl⟩

theorem cover51 (d : Second.Split 7) (h : d = rep51 ∨ d = rep51.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28687.split) (F:=Small82x28687.frame) (T:=29157) ?_
      ⟨Small82x28687.rule, rfl, Small82x28687.primitive, Small82x28687.aligned, Small82x28687.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound51.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep52 : Second.Split 7 := ⟨1,0,4,3,5,3,rfl,rfl,rfl⟩

theorem cover52 (d : Second.Split 7) (h : d = rep52 ∨ d = rep52.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15984.split) (F:=Small82x15984.frame) (T:=16445) ?_
      ⟨Small82x15984.rule, rfl, Small82x15984.primitive, Small82x15984.aligned, Small82x15984.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound52.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep53 : Second.Split 7 := ⟨1,0,5,3,5,2,rfl,rfl,rfl⟩

theorem cover53 (d : Second.Split 7) (h : d = rep53 ∨ d = rep53.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x27750.split) (F:=Small82x27750.frame) (T:=28230) ?_
      ⟨Small82x27750.rule, rfl, Small82x27750.primitive, Small82x27750.aligned, Small82x27750.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound53.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep54 : Second.Split 7 := ⟨1,0,6,3,5,1,rfl,rfl,rfl⟩

theorem cover54 (d : Second.Split 7) (h : d = rep54 ∨ d = rep54.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x29706.split) (F:=Small82x29706.frame) (T:=30176) ?_
      ⟨Small82x29706.rule, rfl, Small82x29706.primitive, Small82x29706.aligned, Small82x29706.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound54.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep55 : Second.Split 7 := ⟨1,0,7,3,5,0,rfl,rfl,rfl⟩

theorem cover55 (d : Second.Split 7) (h : d = rep55 ∨ d = rep55.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x53971.split) (F:=Small82x53971.frame) (T:=54443) ?_
      ⟨Small82x53971.rule, rfl, Small82x53971.primitive, Small82x53971.aligned, Small82x53971.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound55.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep56 : Second.Split 7 := ⟨1,1,0,3,4,7,rfl,rfl,rfl⟩

theorem cover56 (d : Second.Split 7) (h : d = rep56 ∨ d = rep56.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x10454.split) (F:=Small82x10454.frame) (T:=10923) ?_
      ⟨Small82x10454.rule, rfl, Small82x10454.primitive, Small82x10454.aligned, Small82x10454.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound56.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep57 : Second.Split 7 := ⟨1,1,1,3,4,6,rfl,rfl,rfl⟩

theorem cover57 (d : Second.Split 7) (h : d = rep57 ∨ d = rep57.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x31870.split) (F:=Small82x31870.frame) (T:=32079) ?_
      ⟨Small82x31870.rule, rfl, Small82x31870.primitive, Small82x31870.aligned, Small82x31870.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound57.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep58 : Second.Split 7 := ⟨1,1,2,3,4,5,rfl,rfl,rfl⟩

theorem cover58 (d : Second.Split 7) (h : d = rep58 ∨ d = rep58.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x36465.split) (F:=Small82x36465.frame) (T:=36974) ?_
      ⟨Small82x36465.rule, rfl, Small82x36465.primitive, Small82x36465.aligned, Small82x36465.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound58.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep59 : Second.Split 7 := ⟨1,1,3,3,4,4,rfl,rfl,rfl⟩

theorem cover59 (d : Second.Split 7) (h : d = rep59 ∨ d = rep59.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x43474.split) (F:=Small82x43474.frame) (T:=43983) ?_
      ⟨Small82x43474.rule, rfl, Small82x43474.primitive, Small82x43474.aligned, Small82x43474.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound59.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep60 : Second.Split 7 := ⟨1,1,4,3,4,3,rfl,rfl,rfl⟩

theorem cover60 (d : Second.Split 7) (h : d = rep60 ∨ d = rep60.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x44709.split) (F:=Small82x44709.frame) (T:=45207) ?_
      ⟨Small82x44709.rule, rfl, Small82x44709.primitive, Small82x44709.aligned, Small82x44709.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound60.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep61 : Second.Split 7 := ⟨1,1,5,3,4,2,rfl,rfl,rfl⟩

theorem cover61 (d : Second.Split 7) (h : d = rep61 ∨ d = rep61.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28501.split) (F:=Small82x28501.frame) (T:=28975) ?_
      ⟨Small82x28501.rule, rfl, Small82x28501.primitive, Small82x28501.aligned, Small82x28501.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound61.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep62 : Second.Split 7 := ⟨1,1,6,3,4,1,rfl,rfl,rfl⟩

theorem cover62 (d : Second.Split 7) (h : d = rep62 ∨ d = rep62.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x21634.split) (F:=Small82x21634.frame) (T:=22114) ?_
      ⟨Small82x21634.rule, rfl, Small82x21634.primitive, Small82x21634.aligned, Small82x21634.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound62.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep63 : Second.Split 7 := ⟨1,1,7,3,4,0,rfl,rfl,rfl⟩

theorem cover63 (d : Second.Split 7) (h : d = rep63 ∨ d = rep63.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x16173.split) (F:=Small82x16173.frame) (T:=16646) ?_
      ⟨Small82x16173.rule, rfl, Small82x16173.primitive, Small82x16173.aligned, Small82x16173.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound63.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep64 : Second.Split 7 := ⟨1,2,0,3,3,7,rfl,rfl,rfl⟩

theorem cover64 (d : Second.Split 7) (h : d = rep64 ∨ d = rep64.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28665.split) (F:=Small82x28665.frame) (T:=29142) ?_
      ⟨Small82x28665.rule, rfl, Small82x28665.primitive, Small82x28665.aligned, Small82x28665.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound64.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep65 : Second.Split 7 := ⟨1,2,1,3,3,6,rfl,rfl,rfl⟩

theorem cover65 (d : Second.Split 7) (h : d = rep65 ∨ d = rep65.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20409.split) (F:=Small82x20409.frame) (T:=21032) ?_
      ⟨Small82x20409.rule, rfl, Small82x20409.primitive, Small82x20409.aligned, Small82x20409.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound65.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep66 : Second.Split 7 := ⟨1,2,2,3,3,5,rfl,rfl,rfl⟩

theorem cover66 (d : Second.Split 7) (h : d = rep66 ∨ d = rep66.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x17942.split) (F:=Small82x17942.frame) (T:=18443) ?_
      ⟨Small82x17942.rule, rfl, Small82x17942.primitive, Small82x17942.aligned, Small82x17942.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound66.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep67 : Second.Split 7 := ⟨1,2,3,3,3,4,rfl,rfl,rfl⟩

theorem cover67 (d : Second.Split 7) (h : d = rep67 ∨ d = rep67.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x51674.split) (F:=Small82x51674.frame) (T:=52155) ?_
      ⟨Small82x51674.rule, rfl, Small82x51674.primitive, Small82x51674.aligned, Small82x51674.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound67.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep68 : Second.Split 7 := ⟨1,2,4,3,3,3,rfl,rfl,rfl⟩

theorem cover68 (d : Second.Split 7) (h : d = rep68 ∨ d = rep68.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15928.split) (F:=Small82x15928.frame) (T:=16125) ?_
      ⟨Small82x15928.rule, rfl, Small82x15928.primitive, Small82x15928.aligned, Small82x15928.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound68.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep69 : Second.Split 7 := ⟨1,2,5,3,3,2,rfl,rfl,rfl⟩

theorem cover69 (d : Second.Split 7) (h : d = rep69 ∨ d = rep69.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x33362.split) (F:=Small82x33362.frame) (T:=33843) ?_
      ⟨Small82x33362.rule, rfl, Small82x33362.primitive, Small82x33362.aligned, Small82x33362.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound69.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep70 : Second.Split 7 := ⟨1,2,6,3,3,1,rfl,rfl,rfl⟩

theorem cover70 (d : Second.Split 7) (h : d = rep70 ∨ d = rep70.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x25307.split) (F:=Small82x25307.frame) (T:=25914) ?_
      ⟨Small82x25307.rule, rfl, Small82x25307.primitive, Small82x25307.aligned, Small82x25307.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound70.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep71 : Second.Split 7 := ⟨1,2,7,3,3,0,rfl,rfl,rfl⟩

theorem cover71 (d : Second.Split 7) (h : d = rep71 ∨ d = rep71.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x39307.split) (F:=Small82x39307.frame) (T:=40150) ?_
      ⟨Small82x39307.rule, rfl, Small82x39307.primitive, Small82x39307.aligned, Small82x39307.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound71.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep72 : Second.Split 7 := ⟨1,3,0,3,2,7,rfl,rfl,rfl⟩

theorem cover72 (d : Second.Split 7) (h : d = rep72 ∨ d = rep72.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x22220.split) (F:=Small82x22220.frame) (T:=22359) ?_
      ⟨Small82x22220.rule, rfl, Small82x22220.primitive, Small82x22220.aligned, Small82x22220.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound72.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep73 : Second.Split 7 := ⟨1,3,1,3,2,6,rfl,rfl,rfl⟩

theorem cover73 (d : Second.Split 7) (h : d = rep73 ∨ d = rep73.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x32609.split) (F:=Small82x32609.frame) (T:=33153) ?_
      ⟨Small82x32609.rule, rfl, Small82x32609.primitive, Small82x32609.aligned, Small82x32609.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound73.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep74 : Second.Split 7 := ⟨1,3,2,3,2,5,rfl,rfl,rfl⟩

theorem cover74 (d : Second.Split 7) (h : d = rep74 ∨ d = rep74.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x37230.split) (F:=Small82x37230.frame) (T:=37723) ?_
      ⟨Small82x37230.rule, rfl, Small82x37230.primitive, Small82x37230.aligned, Small82x37230.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound74.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep75 : Second.Split 7 := ⟨1,3,3,3,2,4,rfl,rfl,rfl⟩

theorem cover75 (d : Second.Split 7) (h : d = rep75 ∨ d = rep75.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x18392.split) (F:=Small82x18392.frame) (T:=18921) ?_
      ⟨Small82x18392.rule, rfl, Small82x18392.primitive, Small82x18392.aligned, Small82x18392.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound75.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep76 : Second.Split 7 := ⟨1,3,4,3,2,3,rfl,rfl,rfl⟩

theorem cover76 (d : Second.Split 7) (h : d = rep76 ∨ d = rep76.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28868.split) (F:=Small82x28868.frame) (T:=29353) ?_
      ⟨Small82x28868.rule, rfl, Small82x28868.primitive, Small82x28868.aligned, Small82x28868.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound76.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep77 : Second.Split 7 := ⟨1,3,5,3,2,2,rfl,rfl,rfl⟩

theorem cover77 (d : Second.Split 7) (h : d = rep77 ∨ d = rep77.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x37456.split) (F:=Small82x37456.frame) (T:=37945) ?_
      ⟨Small82x37456.rule, rfl, Small82x37456.primitive, Small82x37456.aligned, Small82x37456.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound77.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep78 : Second.Split 7 := ⟨1,3,6,3,2,1,rfl,rfl,rfl⟩

theorem cover78 (d : Second.Split 7) (h : d = rep78 ∨ d = rep78.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x54164.split) (F:=Small82x54164.frame) (T:=54771) ?_
      ⟨Small82x54164.rule, rfl, Small82x54164.primitive, Small82x54164.aligned, Small82x54164.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound78.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep79 : Second.Split 7 := ⟨1,3,7,3,2,0,rfl,rfl,rfl⟩

theorem cover79 (d : Second.Split 7) (h : d = rep79 ∨ d = rep79.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x35466.split) (F:=Small82x35466.frame) (T:=35963) ?_
      ⟨Small82x35466.rule, rfl, Small82x35466.primitive, Small82x35466.aligned, Small82x35466.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound79.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep80 : Second.Split 7 := ⟨1,4,0,3,1,7,rfl,rfl,rfl⟩

theorem cover80 (d : Second.Split 7) (h : d = rep80 ∨ d = rep80.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x16169.split) (F:=Small82x16169.frame) (T:=16308) ?_
      ⟨Small82x16169.rule, rfl, Small82x16169.primitive, Small82x16169.aligned, Small82x16169.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound80.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep81 : Second.Split 7 := ⟨1,4,1,3,1,6,rfl,rfl,rfl⟩

theorem cover81 (d : Second.Split 7) (h : d = rep81 ∨ d = rep81.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x19887.split) (F:=Small82x19887.frame) (T:=20070) ?_
      ⟨Small82x19887.rule, rfl, Small82x19887.primitive, Small82x19887.aligned, Small82x19887.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound81.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep82 : Second.Split 7 := ⟨1,4,2,3,1,5,rfl,rfl,rfl⟩

theorem cover82 (d : Second.Split 7) (h : d = rep82 ∨ d = rep82.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x17016.split) (F:=Small82x17016.frame) (T:=17509) ?_
      ⟨Small82x17016.rule, rfl, Small82x17016.primitive, Small82x17016.aligned, Small82x17016.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound82.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep83 : Second.Split 7 := ⟨1,4,3,3,1,4,rfl,rfl,rfl⟩

theorem cover83 (d : Second.Split 7) (h : d = rep83 ∨ d = rep83.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x18388.split) (F:=Small82x18388.frame) (T:=18873) ?_
      ⟨Small82x18388.rule, rfl, Small82x18388.primitive, Small82x18388.aligned, Small82x18388.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound83.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep84 : Second.Split 7 := ⟨1,4,4,3,1,3,rfl,rfl,rfl⟩

theorem cover84 (d : Second.Split 7) (h : d = rep84 ∨ d = rep84.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20095.split) (F:=Small82x20095.frame) (T:=20589) ?_
      ⟨Small82x20095.rule, rfl, Small82x20095.primitive, Small82x20095.aligned, Small82x20095.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound84.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep85 : Second.Split 7 := ⟨1,4,5,3,1,2,rfl,rfl,rfl⟩

theorem cover85 (d : Second.Split 7) (h : d = rep85 ∨ d = rep85.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x27994.split) (F:=Small82x27994.frame) (T:=28543) ?_
      ⟨Small82x27994.rule, rfl, Small82x27994.primitive, Small82x27994.aligned, Small82x27994.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound85.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep86 : Second.Split 7 := ⟨1,4,6,3,1,1,rfl,rfl,rfl⟩

theorem cover86 (d : Second.Split 7) (h : d = rep86 ∨ d = rep86.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x46975.split) (F:=Small82x46975.frame) (T:=47458) ?_
      ⟨Small82x46975.rule, rfl, Small82x46975.primitive, Small82x46975.aligned, Small82x46975.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound86.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep87 : Second.Split 7 := ⟨1,4,7,3,1,0,rfl,rfl,rfl⟩

theorem cover87 (d : Second.Split 7) (h : d = rep87 ∨ d = rep87.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x28880.split) (F:=Small82x28880.frame) (T:=29096) ?_
      ⟨Small82x28880.rule, rfl, Small82x28880.primitive, Small82x28880.aligned, Small82x28880.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound87.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep88 : Second.Split 7 := ⟨1,5,0,3,0,7,rfl,rfl,rfl⟩

theorem cover88 (d : Second.Split 7) (h : d = rep88 ∨ d = rep88.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34184.split) (F:=Small82x34184.frame) (T:=34742) ?_
      ⟨Small82x34184.rule, rfl, Small82x34184.primitive, Small82x34184.aligned, Small82x34184.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound88.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep89 : Second.Split 7 := ⟨1,5,1,3,0,6,rfl,rfl,rfl⟩

theorem cover89 (d : Second.Split 7) (h : d = rep89 ∨ d = rep89.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x35014.split) (F:=Small82x35014.frame) (T:=35199) ?_
      ⟨Small82x35014.rule, rfl, Small82x35014.primitive, Small82x35014.aligned, Small82x35014.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound89.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep90 : Second.Split 7 := ⟨1,5,2,3,0,5,rfl,rfl,rfl⟩

theorem cover90 (d : Second.Split 7) (h : d = rep90 ∨ d = rep90.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x17369.split) (F:=Small82x17369.frame) (T:=17847) ?_
      ⟨Small82x17369.rule, rfl, Small82x17369.primitive, Small82x17369.aligned, Small82x17369.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound90.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep91 : Second.Split 7 := ⟨1,5,3,3,0,4,rfl,rfl,rfl⟩

theorem cover91 (d : Second.Split 7) (h : d = rep91 ∨ d = rep91.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x33264.split) (F:=Small82x33264.frame) (T:=33765) ?_
      ⟨Small82x33264.rule, rfl, Small82x33264.primitive, Small82x33264.aligned, Small82x33264.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound91.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep92 : Second.Split 7 := ⟨1,5,4,3,0,3,rfl,rfl,rfl⟩

theorem cover92 (d : Second.Split 7) (h : d = rep92 ∨ d = rep92.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x35354.split) (F:=Small82x35354.frame) (T:=35906) ?_
      ⟨Small82x35354.rule, rfl, Small82x35354.primitive, Small82x35354.aligned, Small82x35354.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound92.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep93 : Second.Split 7 := ⟨1,5,5,3,0,2,rfl,rfl,rfl⟩

theorem cover93 (d : Second.Split 7) (h : d = rep93 ∨ d = rep93.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x14238.split) (F:=Small82x14238.frame) (T:=14979) ?_
      ⟨Small82x14238.rule, rfl, Small82x14238.primitive, Small82x14238.aligned, Small82x14238.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound93.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep94 : Second.Split 7 := ⟨1,5,6,3,0,1,rfl,rfl,rfl⟩

theorem cover94 (d : Second.Split 7) (h : d = rep94 ∨ d = rep94.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x12713.split) (F:=Small82x12713.frame) (T:=13262) ?_
      ⟨Small82x12713.rule, rfl, Small82x12713.primitive, Small82x12713.aligned, Small82x12713.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound94.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep95 : Second.Split 7 := ⟨1,5,7,3,0,0,rfl,rfl,rfl⟩

theorem cover95 (d : Second.Split 7) (h : d = rep95 ∨ d = rep95.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x25362.split) (F:=Small82x25362.frame) (T:=25973) ?_
      ⟨Small82x25362.rule, rfl, Small82x25362.primitive, Small82x25362.aligned, Small82x25362.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound95.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep96 : Second.Split 7 := ⟨2,0,0,2,5,7,rfl,rfl,rfl⟩

theorem cover96 (d : Second.Split 7) (h : d = rep96 ∨ d = rep96.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15475.split) (F:=Small82x15475.frame) (T:=15944) ?_
      ⟨Small82x15475.rule, rfl, Small82x15475.primitive, Small82x15475.aligned, Small82x15475.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound96.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep97 : Second.Split 7 := ⟨2,0,1,2,5,6,rfl,rfl,rfl⟩

theorem cover97 (d : Second.Split 7) (h : d = rep97 ∨ d = rep97.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x11659.split) (F:=Small82x11659.frame) (T:=12128) ?_
      ⟨Small82x11659.rule, rfl, Small82x11659.primitive, Small82x11659.aligned, Small82x11659.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound97.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep98 : Second.Split 7 := ⟨2,0,2,2,5,5,rfl,rfl,rfl⟩

theorem cover98 (d : Second.Split 7) (h : d = rep98 ∨ d = rep98.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20593.split) (F:=Small82x20593.frame) (T:=21077) ?_
      ⟨Small82x20593.rule, rfl, Small82x20593.primitive, Small82x20593.aligned, Small82x20593.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound98.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep99 : Second.Split 7 := ⟨2,0,3,2,5,4,rfl,rfl,rfl⟩

theorem cover99 (d : Second.Split 7) (h : d = rep99 ∨ d = rep99.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x42681.split) (F:=Small82x42681.frame) (T:=43149) ?_
      ⟨Small82x42681.rule, rfl, Small82x42681.primitive, Small82x42681.aligned, Small82x42681.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound99.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep100 : Second.Split 7 := ⟨2,0,4,2,5,3,rfl,rfl,rfl⟩

theorem cover100 (d : Second.Split 7) (h : d = rep100 ∨ d = rep100.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x29822.split) (F:=Small82x29822.frame) (T:=30295) ?_
      ⟨Small82x29822.rule, rfl, Small82x29822.primitive, Small82x29822.aligned, Small82x29822.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound100.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep101 : Second.Split 7 := ⟨2,0,5,2,5,2,rfl,rfl,rfl⟩

theorem cover101 (d : Second.Split 7) (h : d = rep101 ∨ d = rep101.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x20292.split) (F:=Small82x20292.frame) (T:=20760) ?_
      ⟨Small82x20292.rule, rfl, Small82x20292.primitive, Small82x20292.aligned, Small82x20292.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound101.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep102 : Second.Split 7 := ⟨2,0,6,2,5,1,rfl,rfl,rfl⟩

theorem cover102 (d : Second.Split 7) (h : d = rep102 ∨ d = rep102.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x15452.split) (F:=Small82x15452.frame) (T:=15964) ?_
      ⟨Small82x15452.rule, rfl, Small82x15452.primitive, Small82x15452.aligned, Small82x15452.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound102.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep103 : Second.Split 7 := ⟨2,0,7,2,5,0,rfl,rfl,rfl⟩

theorem cover103 (d : Second.Split 7) (h : d = rep103 ∨ d = rep103.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x18710.split) (F:=Small82x18710.frame) (T:=19230) ?_
      ⟨Small82x18710.rule, rfl, Small82x18710.primitive, Small82x18710.aligned, Small82x18710.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound103.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep104 : Second.Split 7 := ⟨2,1,0,2,4,7,rfl,rfl,rfl⟩

theorem cover104 (d : Second.Split 7) (h : d = rep104 ∨ d = rep104.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x11926.split) (F:=Small82x11926.frame) (T:=12403) ?_
      ⟨Small82x11926.rule, rfl, Small82x11926.primitive, Small82x11926.aligned, Small82x11926.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound104.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep105 : Second.Split 7 := ⟨2,1,1,2,4,6,rfl,rfl,rfl⟩

theorem cover105 (d : Second.Split 7) (h : d = rep105 ∨ d = rep105.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x17979.split) (F:=Small82x17979.frame) (T:=18456) ?_
      ⟨Small82x17979.rule, rfl, Small82x17979.primitive, Small82x17979.aligned, Small82x17979.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound105.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep106 : Second.Split 7 := ⟨2,1,2,2,4,5,rfl,rfl,rfl⟩

theorem cover106 (d : Second.Split 7) (h : d = rep106 ∨ d = rep106.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x66685.split) (F:=Small82x66685.frame) (T:=67198) ?_
      ⟨Small82x66685.rule, rfl, Small82x66685.primitive, Small82x66685.aligned, Small82x66685.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound106.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep107 : Second.Split 7 := ⟨2,1,3,2,4,4,rfl,rfl,rfl⟩

theorem cover107 (d : Second.Split 7) (h : d = rep107 ∨ d = rep107.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34573.split) (F:=Small82x34573.frame) (T:=35054) ?_
      ⟨Small82x34573.rule, rfl, Small82x34573.primitive, Small82x34573.aligned, Small82x34573.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound107.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep108 : Second.Split 7 := ⟨2,1,4,2,4,3,rfl,rfl,rfl⟩

theorem cover108 (d : Second.Split 7) (h : d = rep108 ∨ d = rep108.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x21724.split) (F:=Small82x21724.frame) (T:=22225) ?_
      ⟨Small82x21724.rule, rfl, Small82x21724.primitive, Small82x21724.aligned, Small82x21724.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound108.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep109 : Second.Split 7 := ⟨2,1,5,2,4,2,rfl,rfl,rfl⟩

theorem cover109 (d : Second.Split 7) (h : d = rep109 ∨ d = rep109.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34175.split) (F:=Small82x34175.frame) (T:=34651) ?_
      ⟨Small82x34175.rule, rfl, Small82x34175.primitive, Small82x34175.aligned, Small82x34175.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound109.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep110 : Second.Split 7 := ⟨2,1,6,2,4,1,rfl,rfl,rfl⟩

theorem cover110 (d : Second.Split 7) (h : d = rep110 ∨ d = rep110.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x19040.split) (F:=Small82x19040.frame) (T:=19540) ?_
      ⟨Small82x19040.rule, rfl, Small82x19040.primitive, Small82x19040.aligned, Small82x19040.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound110.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep111 : Second.Split 7 := ⟨2,1,7,2,4,0,rfl,rfl,rfl⟩

theorem cover111 (d : Second.Split 7) (h : d = rep111 ∨ d = rep111.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x23110.split) (F:=Small82x23110.frame) (T:=23611) ?_
      ⟨Small82x23110.rule, rfl, Small82x23110.primitive, Small82x23110.aligned, Small82x23110.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound111.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep112 : Second.Split 7 := ⟨2,2,0,2,3,7,rfl,rfl,rfl⟩

theorem cover112 (d : Second.Split 7) (h : d = rep112 ∨ d = rep112.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x12940.split) (F:=Small82x12940.frame) (T:=13425) ?_
      ⟨Small82x12940.rule, rfl, Small82x12940.primitive, Small82x12940.aligned, Small82x12940.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound112.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep113 : Second.Split 7 := ⟨2,2,1,2,3,6,rfl,rfl,rfl⟩

theorem cover113 (d : Second.Split 7) (h : d = rep113 ∨ d = rep113.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x10092.split) (F:=Small82x10092.frame) (T:=10576) ?_
      ⟨Small82x10092.rule, rfl, Small82x10092.primitive, Small82x10092.aligned, Small82x10092.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound113.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep114 : Second.Split 7 := ⟨2,2,2,2,3,5,rfl,rfl,rfl⟩

theorem cover114 (d : Second.Split 7) (h : d = rep114 ∨ d = rep114.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x45916.split) (F:=Small82x45916.frame) (T:=46409) ?_
      ⟨Small82x45916.rule, rfl, Small82x45916.primitive, Small82x45916.aligned, Small82x45916.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound114.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep115 : Second.Split 7 := ⟨2,2,3,2,3,4,rfl,rfl,rfl⟩

theorem cover115 (d : Second.Split 7) (h : d = rep115 ∨ d = rep115.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x29720.split) (F:=Small82x29720.frame) (T:=30241) ?_
      ⟨Small82x29720.rule, rfl, Small82x29720.primitive, Small82x29720.aligned, Small82x29720.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound115.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep116 : Second.Split 7 := ⟨2,2,4,2,3,3,rfl,rfl,rfl⟩

theorem cover116 (d : Second.Split 7) (h : d = rep116 ∨ d = rep116.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x37420.split) (F:=Small82x37420.frame) (T:=37905) ?_
      ⟨Small82x37420.rule, rfl, Small82x37420.primitive, Small82x37420.aligned, Small82x37420.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound116.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep117 : Second.Split 7 := ⟨2,2,5,2,3,2,rfl,rfl,rfl⟩

theorem cover117 (d : Second.Split 7) (h : d = rep117 ∨ d = rep117.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x34322.split) (F:=Small82x34322.frame) (T:=34827) ?_
      ⟨Small82x34322.rule, rfl, Small82x34322.primitive, Small82x34322.aligned, Small82x34322.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound117.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep118 : Second.Split 7 := ⟨2,2,6,2,3,1,rfl,rfl,rfl⟩

theorem cover118 (d : Second.Split 7) (h : d = rep118 ∨ d = rep118.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x21745.split) (F:=Small82x21745.frame) (T:=22234) ?_
      ⟨Small82x21745.rule, rfl, Small82x21745.primitive, Small82x21745.aligned, Small82x21745.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound118.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

def rep119 : Second.Split 7 := ⟨2,2,7,2,3,0,rfl,rfl,rfl⟩

theorem cover119 (d : Second.Split 7) (h : d = rep119 ∨ d = rep119.flip)
    (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:=Small82x14748.split) (F:=Small82x14748.frame) (T:=15241) ?_
      ⟨Small82x14748.rule, rfl, Small82x14748.primitive, Small82x14748.aligned, Small82x14748.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ (Bound119.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl

theorem every_order (d : Second.Split 7) (M : Nat) (size : M = 82 ∨ 165 ≤ M) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=4-a := by omega
    have b1 : B=5-b := by omega
    have c1 : C=7-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact cover70 _ (Or.inl rfl) _ size
    · exact cover71 _ (Or.inl rfl) _ size
    · exact cover72 _ (Or.inl rfl) _ size
    · exact cover73 _ (Or.inl rfl) _ size
    · exact cover74 _ (Or.inl rfl) _ size
    · exact cover75 _ (Or.inl rfl) _ size
    · exact cover76 _ (Or.inl rfl) _ size
    · exact cover77 _ (Or.inl rfl) _ size
    · exact cover78 _ (Or.inl rfl) _ size
    · exact cover79 _ (Or.inl rfl) _ size
    · exact cover80 _ (Or.inl rfl) _ size
    · exact cover81 _ (Or.inl rfl) _ size
    · exact cover82 _ (Or.inl rfl) _ size
    · exact cover83 _ (Or.inl rfl) _ size
    · exact cover84 _ (Or.inl rfl) _ size
    · exact cover85 _ (Or.inl rfl) _ size
    · exact cover86 _ (Or.inl rfl) _ size
    · exact cover87 _ (Or.inl rfl) _ size
    · exact cover88 _ (Or.inl rfl) _ size
    · exact cover89 _ (Or.inl rfl) _ size
    · exact cover90 _ (Or.inl rfl) _ size
    · exact cover91 _ (Or.inl rfl) _ size
    · exact cover92 _ (Or.inl rfl) _ size
    · exact cover93 _ (Or.inl rfl) _ size
    · exact cover94 _ (Or.inl rfl) _ size
    · exact cover95 _ (Or.inl rfl) _ size
    · exact cover96 _ (Or.inl rfl) _ size
    · exact cover97 _ (Or.inl rfl) _ size
    · exact cover98 _ (Or.inl rfl) _ size
    · exact cover99 _ (Or.inl rfl) _ size
    · exact cover100 _ (Or.inl rfl) _ size
    · exact cover101 _ (Or.inl rfl) _ size
    · exact cover102 _ (Or.inl rfl) _ size
    · exact cover103 _ (Or.inl rfl) _ size
    · exact cover104 _ (Or.inl rfl) _ size
    · exact cover105 _ (Or.inl rfl) _ size
    · exact cover106 _ (Or.inl rfl) _ size
    · exact cover107 _ (Or.inl rfl) _ size
    · exact cover108 _ (Or.inl rfl) _ size
    · exact cover109 _ (Or.inl rfl) _ size
    · exact cover110 _ (Or.inl rfl) _ size
    · exact cover111 _ (Or.inl rfl) _ size
    · exact cover112 _ (Or.inl rfl) _ size
    · exact cover113 _ (Or.inl rfl) _ size
    · exact cover114 _ (Or.inl rfl) _ size
    · exact cover115 _ (Or.inl rfl) _ size
    · exact cover116 _ (Or.inl rfl) _ size
    · exact cover117 _ (Or.inl rfl) _ size
    · exact cover118 _ (Or.inl rfl) _ size
    · exact cover119 _ (Or.inl rfl) _ size
    · exact cover119 _ (Or.inr rfl) _ size
    · exact cover118 _ (Or.inr rfl) _ size
    · exact cover117 _ (Or.inr rfl) _ size
    · exact cover116 _ (Or.inr rfl) _ size
    · exact cover115 _ (Or.inr rfl) _ size
    · exact cover114 _ (Or.inr rfl) _ size
    · exact cover113 _ (Or.inr rfl) _ size
    · exact cover112 _ (Or.inr rfl) _ size
    · exact cover111 _ (Or.inr rfl) _ size
    · exact cover110 _ (Or.inr rfl) _ size
    · exact cover109 _ (Or.inr rfl) _ size
    · exact cover108 _ (Or.inr rfl) _ size
    · exact cover107 _ (Or.inr rfl) _ size
    · exact cover106 _ (Or.inr rfl) _ size
    · exact cover105 _ (Or.inr rfl) _ size
    · exact cover104 _ (Or.inr rfl) _ size
    · exact cover103 _ (Or.inr rfl) _ size
    · exact cover102 _ (Or.inr rfl) _ size
    · exact cover101 _ (Or.inr rfl) _ size
    · exact cover100 _ (Or.inr rfl) _ size
    · exact cover99 _ (Or.inr rfl) _ size
    · exact cover98 _ (Or.inr rfl) _ size
    · exact cover97 _ (Or.inr rfl) _ size
    · exact cover96 _ (Or.inr rfl) _ size
    · exact cover95 _ (Or.inr rfl) _ size
    · exact cover94 _ (Or.inr rfl) _ size
    · exact cover93 _ (Or.inr rfl) _ size
    · exact cover92 _ (Or.inr rfl) _ size
    · exact cover91 _ (Or.inr rfl) _ size
    · exact cover90 _ (Or.inr rfl) _ size
    · exact cover89 _ (Or.inr rfl) _ size
    · exact cover88 _ (Or.inr rfl) _ size
    · exact cover87 _ (Or.inr rfl) _ size
    · exact cover86 _ (Or.inr rfl) _ size
    · exact cover85 _ (Or.inr rfl) _ size
    · exact cover84 _ (Or.inr rfl) _ size
    · exact cover83 _ (Or.inr rfl) _ size
    · exact cover82 _ (Or.inr rfl) _ size
    · exact cover81 _ (Or.inr rfl) _ size
    · exact cover80 _ (Or.inr rfl) _ size
    · exact cover79 _ (Or.inr rfl) _ size
    · exact cover78 _ (Or.inr rfl) _ size
    · exact cover77 _ (Or.inr rfl) _ size
    · exact cover76 _ (Or.inr rfl) _ size
    · exact cover75 _ (Or.inr rfl) _ size
    · exact cover74 _ (Or.inr rfl) _ size
    · exact cover73 _ (Or.inr rfl) _ size
    · exact cover72 _ (Or.inr rfl) _ size
    · exact cover71 _ (Or.inr rfl) _ size
    · exact cover70 _ (Or.inr rfl) _ size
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
end Direct9
