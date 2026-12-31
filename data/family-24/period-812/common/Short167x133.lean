import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort167x133 215 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200300400500000100000100000100200000100000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 10372
#last_grid gridShort167x133 runShort167x133

namespace Short167x133
def rule := Lift.literal 214 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 156, 158, 164, 165, 166, 176, 187, 198, 209]
def split : Second.Split 9 := ⟨1,5,3,5,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200300400500000100000100000100200000100000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 156, 158, 164, 165, 166, 176, 187, 198, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=214) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 156, 158, 164, 165, 166, 176, 187, 198, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 10372 (start 25) gridShort167x133 := runShort167x133

theorem grid : Lift.gate 215 22 25 frame split 69927
    (Carrier.stop 215 schedule gridShort167x133) = true := by decide +kernel

theorem entered : Lift.Entry rule 69927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,46,41⟩ 214 25 69927
    (Carrier.stop 215 schedule gridShort167x133) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69927 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69927 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 156, 158, 164, 165, 166]

theorem transferred : RawEntry witness split 69927 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69927 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69927 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69927) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69927+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69927) transferred.1.lift transferred.2

theorem length : witness.turns.length = 167 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short167x133
