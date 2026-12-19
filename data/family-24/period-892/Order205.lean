import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder205 152 0xb00000000100000000100200300000100000000000000000000000000000000100200000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 9834
#last_grid gridOrder205 runOrder205

namespace Order205
def rule := Lift.literal 151 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 146, 147, 149, 150]
def split : Second.Split 10 := ⟨5,8,3,2,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00000000100000000100200300000100000000000000000000000000000000100200000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 146, 147, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 146, 147, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 9834 (start 21) gridOrder205 := runOrder205

theorem grid : Lift.gate 152 19 21 frame split 69146
    (Carrier.stop 152 schedule gridOrder205) = true := by decide +kernel

theorem entered : Lift.Entry rule 69146 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,47,47⟩ 151 21 69146
    (Carrier.stop 152 schedule gridOrder205) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69146 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69146 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 146, 147, 149, 150]

theorem transferred : RawEntry witness split 69146 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69146 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69146 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69146) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69146+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69146) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69146 frame ∧
      Highway (fun i => orbit v (69146+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order205
