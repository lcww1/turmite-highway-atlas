import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x175 199 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000000100200000100200300000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 11459
#last_grid gridShort166x175 runShort166x175

namespace Short166x175
def rule := Lift.literal 198 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 156, 159, 160, 161, 162, 175, 186, 197]
def split : Second.Split 9 := ⟨4,6,4,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00000000000000100200000100200300000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 156, 159, 160, 161, 162, 175, 186, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=198) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 156, 159, 160, 161, 162, 175, 186, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 11459 (start 21) gridShort166x175 := runShort166x175

theorem grid : Lift.gate 199 16 21 frame split 69103
    (Carrier.stop 199 schedule gridShort166x175) = true := by decide +kernel

theorem entered : Lift.Entry rule 69103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,43,43⟩ 198 21 69103
    (Carrier.stop 199 schedule gridShort166x175) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69103 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 156, 159, 160, 161, 162]

theorem transferred : RawEntry witness split 69103 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69103 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69103+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69103) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x175
