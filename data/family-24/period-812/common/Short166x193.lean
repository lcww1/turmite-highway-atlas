import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort166x193 208 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000100000000000000000100000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 35 "" 16384 8243
#last_grid gridShort166x193 runShort166x193

namespace Short166x193
def rule := Lift.literal 207 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 155, 156, 157, 158, 159, 161, 163, 164, 175, 186, 197]
def split : Second.Split 9 := ⟨2,3,3,4,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000100000000000000000100000000000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 155, 156, 157, 158, 159, 161, 163, 164, 175, 186, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=207) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 155, 156, 157, 158, 159, 161, 163, 164, 175, 186, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 8243 (start 35) gridShort166x193 := runShort166x193

theorem grid : Lift.gate 208 13 35 frame split 59705
    (Carrier.stop 208 schedule gridShort166x193) = true := by decide +kernel

theorem entered : Lift.Entry rule 59705 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-15,46,39⟩ 207 35 59705
    (Carrier.stop 208 schedule gridShort166x193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59705 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59705 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 152, 153, 155, 156, 157, 158, 159, 161, 163, 164]

theorem transferred : RawEntry witness split 59705 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59705 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59705 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59705) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59705+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=59705) transferred.1.lift transferred.2

theorem length : witness.turns.length = 166 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short166x193
