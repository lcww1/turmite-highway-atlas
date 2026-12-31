import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort167x206 212 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400000100000100000000000000100200000100200300400500000100000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 31 "" 16384 8665
#last_grid gridShort167x206 runShort167x206

namespace Short167x206
def rule := Lift.literal 211 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 144, 150, 153, 154, 155, 156, 158, 160, 165, 166, 176, 187, 198, 209]
def split : Second.Split 9 := ⟨4,3,3,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400000100000100000000000000100200000100200300400500000100000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 144, 150, 153, 154, 155, 156, 158, 160, 165, 166, 176, 187, 198, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=211) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 144, 150, 153, 154, 155, 156, 158, 160, 165, 166, 176, 187, 198, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 8665 (start 31) gridShort167x206 := runShort167x206

theorem grid : Lift.gate 212 14 31 frame split 62849
    (Carrier.stop 212 schedule gridShort167x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 62849 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-15,46,40⟩ 211 31 62849
    (Carrier.stop 212 schedule gridShort167x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62849 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62849 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 144, 150, 153, 154, 155, 156, 158, 160, 165, 166]

theorem transferred : RawEntry witness split 62849 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62849 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62849 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62849) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62849+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=62849) transferred.1.lift transferred.2

theorem length : witness.turns.length = 167 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short167x206
