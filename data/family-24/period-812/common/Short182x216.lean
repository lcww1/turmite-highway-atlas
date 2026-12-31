import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort182x216 195 0xa00b00c00000100200300400500600700800900000100000100000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 9878
#last_grid gridShort182x216 runShort182x216

namespace Short182x216
def rule := Lift.literal 194 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 181, 191]
def split : Second.Split 9 := ⟨2,5,6,4,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900000100000100000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 181, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=194) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 181, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 9878 (start 22) gridShort182x216 := runShort182x216

theorem grid : Lift.gate 195 27 22 frame split 78423
    (Carrier.stop 195 schedule gridShort182x216) = true := by decide +kernel

theorem entered : Lift.Entry rule 78423 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-34,45,55⟩ 194 22 78423
    (Carrier.stop 195 schedule gridShort182x216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78423 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78423 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 181]

theorem transferred : RawEntry witness split 78423 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78423 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78423 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=78423) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78423+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=78423) transferred.1.lift transferred.2

theorem length : witness.turns.length = 182 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short182x216
