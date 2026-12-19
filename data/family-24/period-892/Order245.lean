import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder245 180 0xb00c00000000000000100000100000100000100200000100200300000100200300000100000000100200300400000100000100200000100000100200000100000100200000000100000100000000000000100000000000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 8520
#last_grid gridOrder245 runOrder245

namespace Order245
def rule := Lift.literal 179 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 133, 134, 137, 139, 142, 144, 147, 149, 154, 155, 157, 161, 165, 168, 170, 172, 174, 175, 176, 177]
def split : Second.Split 10 := ⟨2,4,3,5,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00c00000000000000100000100000100000100200000100200300000100200300000100000000100200300400000100000100200000100000100200000100000100200000000100000100000000000000100000000000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 133, 134, 137, 139, 142, 144, 147, 149, 154, 155, 157, 161, 165, 168, 170, 172, 174, 175, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=179) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 133, 134, 137, 139, 142, 144, 147, 149, 154, 155, 157, 161, 165, 168, 170, 172, 174, 175, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 8520 (start 20) gridOrder245 := runOrder245

theorem grid : Lift.gate 180 15 20 frame split 63366
    (Carrier.stop 180 schedule gridOrder245) = true := by decide +kernel

theorem entered : Lift.Entry rule 63366 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,45,46⟩ 179 20 63366
    (Carrier.stop 180 schedule gridOrder245) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63366 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63366 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 133, 134, 137, 139, 142, 144, 147, 149, 154, 155, 157, 161, 165, 168, 170, 172, 174, 175, 176, 177]

theorem transferred : RawEntry witness split 63366 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63366 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63366 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63366) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63366+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63366) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63366 frame ∧
      Highway (fun i => orbit v (63366+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order245
