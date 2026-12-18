import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder028 117 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00e00000100000000100000000000100200000000100200300000100200300400000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1549
#last_grid gridOrder028 runOrder028

namespace Order028
def rule := Lift.literal 116 [9, 20, 31, 42, 53, 63, 64, 65, 68, 73, 77, 78, 81, 82, 83, 85, 86, 88, 103, 114]
def split : Second.Split 9 := ⟨0,2,8,6,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00e00000100000000100000000000100200000000100200300000100200300400000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 117 schedule :=
  Lift.checked (k:=116) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 73, 77, 78, 81, 82, 83, 85, 86, 88, 103, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=116) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 73, 77, 78, 81, 82, 83, 85, 86, 88, 103, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 117 schedule 1549 (start 11) gridOrder028 := runOrder028

theorem grid : Lift.gate 117 15 11 frame split 16752
    (Carrier.stop 117 schedule gridOrder028) = true := by decide +kernel

theorem entered : Lift.Entry rule 16752 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-23,28,29⟩ 116 11 16752
    (Carrier.stop 117 schedule gridOrder028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16752 ≤ 116 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16752 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 68, 73, 77, 78, 81, 82, 83, 85, 86, 88]

theorem transferred : RawEntry witness split 16752 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16752 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16752 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16752) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16752+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16752) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 116 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16752 frame ∧
      Highway (fun i => orbit v (16752+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=116) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order028
