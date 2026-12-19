import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder215 159 0xb00000100000100200000100000000000100200000100200000100200000100200000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 6283
#last_grid gridOrder215 runOrder215

namespace Order215
def rule := Lift.literal 158 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 139, 142, 145, 148, 149, 150, 152, 155, 157]
def split : Second.Split 10 := ⟨5,7,4,2,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100000100200000100000000000100200000100200000100200000100200000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 139, 142, 145, 148, 149, 150, 152, 155, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=158) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 139, 142, 145, 148, 149, 150, 152, 155, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 6283 (start 21) gridOrder215 := runOrder215

theorem grid : Lift.gate 159 13 21 frame split 44515
    (Carrier.stop 159 schedule gridOrder215) = true := by decide +kernel

theorem entered : Lift.Entry rule 44515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,38,39⟩ 158 21 44515
    (Carrier.stop 159 schedule gridOrder215) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44515 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 139, 142, 145, 148, 149, 150, 152, 155, 157]

theorem transferred : RawEntry witness split 44515 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44515 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44515+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44515 frame ∧
      Highway (fun i => orbit v (44515+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order215
