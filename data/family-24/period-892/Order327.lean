import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder327 171 0xb00c00d00000000000000100200000000000100200000100000100200000000000000100000100200000100000000000000000000000100200300000000000100000100000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 4278
#last_grid gridOrder327 runOrder327

namespace Order327
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 121, 124, 125, 127, 129, 130, 131, 135, 136, 137, 138, 139, 140, 141, 143, 146, 148, 149, 150, 151, 154, 156, 159, 160, 161, 164, 165, 166, 167]
def split : Second.Split 10 := ⟨3,2,8,4,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xb00c00d00000000000000100200000000000100200000100000100200000000000000100000100200000100000000000000000000000100200300000000000100000100000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 121, 124, 125, 127, 129, 130, 131, 135, 136, 137, 138, 139, 140, 141, 143, 146, 148, 149, 150, 151, 154, 156, 159, 160, 161, 164, 165, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 121, 124, 125, 127, 129, 130, 131, 135, 136, 137, 138, 139, 140, 141, 143, 146, 148, 149, 150, 151, 154, 156, 159, 160, 161, 164, 165, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 4278 (start 16) gridOrder327 := runOrder327

theorem grid : Lift.gate 171 13 16 frame split 33401
    (Carrier.stop 171 schedule gridOrder327) = true := by decide +kernel

theorem entered : Lift.Entry rule 33401 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,33,32⟩ 170 16 33401
    (Carrier.stop 171 schedule gridOrder327) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33401 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33401 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 121, 124, 125, 127, 129, 130, 131, 135, 136, 137, 138, 139, 140, 141, 143, 146, 148, 149, 150, 151, 154, 156, 159, 160, 161, 164, 165, 166, 167]

theorem transferred : RawEntry witness split 33401 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33401 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33401 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33401) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33401+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33401) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33401 frame ∧
      Highway (fun i => orbit v (33401+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order327
