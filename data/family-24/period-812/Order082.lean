import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder082 129 0xa00b00000100000100200300000000000000100200300400500600700000100000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2768
#last_grid gridOrder082 runOrder082

namespace Order082
def rule := Lift.literal 128 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 117, 118, 119, 120, 124, 126]
def split : Second.Split 9 := ⟨5,7,7,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00b00000100000100200300000000000000100200300400500600700000100000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 117, 118, 119, 120, 124, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=128) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 117, 118, 119, 120, 124, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 2768 (start 14) gridOrder082 := runOrder082

theorem grid : Lift.gate 129 14 14 frame split 26433
    (Carrier.stop 129 schedule gridOrder082) = true := by decide +kernel

theorem entered : Lift.Entry rule 26433 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-14,30,29⟩ 128 14 26433
    (Carrier.stop 129 schedule gridOrder082) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26433 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26433 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 109, 117, 118, 119, 120, 124, 126]

theorem transferred : RawEntry witness split 26433 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26433 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26433 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26433) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26433+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26433) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26433 frame ∧
      Highway (fun i => orbit v (26433+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order082
