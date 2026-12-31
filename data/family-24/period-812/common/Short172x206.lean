import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort172x206 196 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000000000000100000100200000000100000100000000000100000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 46 "" 16384 11739
#last_grid gridShort172x206 runShort172x206

namespace Short172x206
def rule := Lift.literal 195 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 156, 157, 159, 161, 162, 165, 167, 168, 169, 170, 181, 192]
def split : Second.Split 9 := ⟨4,3,3,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000000000000100000100200000000100000100000000000100000100000100200300000100000100000000000100000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 156, 157, 159, 161, 162, 165, 167, 168, 169, 170, 181, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=195) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 156, 157, 159, 161, 162, 165, 167, 168, 169, 170, 181, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 11739 (start 46) gridShort172x206 := runShort172x206

theorem grid : Lift.gate 196 17 46 frame split 84061
    (Carrier.stop 196 schedule gridShort172x206) = true := by decide +kernel

theorem entered : Lift.Entry rule 84061 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-42,-18,57,46⟩ 195 46 84061
    (Carrier.stop 196 schedule gridShort172x206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84061 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84061 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 138, 139, 141, 142, 143, 145, 147, 151, 153, 155, 156, 157, 159, 161, 162, 165, 167, 168, 169, 170]

theorem transferred : RawEntry witness split 84061 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84061 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84061 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=84061) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84061+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=84061) transferred.1.lift transferred.2

theorem length : witness.turns.length = 172 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short172x206
