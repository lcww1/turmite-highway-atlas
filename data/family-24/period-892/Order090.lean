import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder090 158 0xb00000100200300000000100200000100200300400500600000000000100200300000100000000000000100200000000000000000100000100200300400500600000100200000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3089
#last_grid gridOrder090 runOrder090

namespace Order090
def rule := Lift.literal 157 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 121, 123, 124, 125, 126, 127, 130, 131, 132, 133, 135, 139, 140, 141, 148, 151, 152, 156]
def split : Second.Split 10 := ⟨0,8,2,7,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xb00000100200300000000100200000100200300400500600000000000100200300000100000000000000100200000000000000000100000100200300400500600000100200000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 121, 123, 124, 125, 126, 127, 130, 131, 132, 133, 135, 139, 140, 141, 148, 151, 152, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 121, 123, 124, 125, 126, 127, 130, 131, 132, 133, 135, 139, 140, 141, 148, 151, 152, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 3089 (start 21) gridOrder090 := runOrder090

theorem grid : Lift.gate 158 13 21 frame split 27247
    (Carrier.stop 158 schedule gridOrder090) = true := by decide +kernel

theorem entered : Lift.Entry rule 27247 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,32,29⟩ 157 21 27247
    (Carrier.stop 158 schedule gridOrder090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27247 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27247 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 121, 123, 124, 125, 126, 127, 130, 131, 132, 133, 135, 139, 140, 141, 148, 151, 152, 156]

theorem transferred : RawEntry witness split 27247 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27247 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27247 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27247) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27247+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27247) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27247 frame ∧
      Highway (fun i => orbit v (27247+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order090
