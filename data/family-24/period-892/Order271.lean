import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder271 139 0xb00000000100200300000000000000000000100000100000100200000100000000000000000100200000000000000000000100000100000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 7587
#last_grid gridOrder271 runOrder271

namespace Order271
def rule := Lift.literal 138 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 123, 125, 127, 128, 129, 130, 131, 132, 136, 137]
def split : Second.Split 10 := ⟨2,6,7,5,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xb00000000100200300000000000000000000100000100000100200000100000000000000000100200000000000000000000100000100000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 123, 125, 127, 128, 129, 130, 131, 132, 136, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 123, 125, 127, 128, 129, 130, 131, 132, 136, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 7587 (start 19) gridOrder271 := runOrder271

theorem grid : Lift.gate 139 15 19 frame split 54508
    (Carrier.stop 139 schedule gridOrder271) = true := by decide +kernel

theorem entered : Lift.Entry rule 54508 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,45,40⟩ 138 19 54508
    (Carrier.stop 139 schedule gridOrder271) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54508 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54508 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 104, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 123, 125, 127, 128, 129, 130, 131, 132, 136, 137]

theorem transferred : RawEntry witness split 54508 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54508 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54508 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54508) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54508+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54508) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54508 frame ∧
      Highway (fun i => orbit v (54508+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order271
