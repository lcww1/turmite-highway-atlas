import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder141 136 0xb00c00d00000000000000000100200000100000100200300400500600000100000100200000000000000100000100200300400500600000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 3827
#last_grid gridOrder141 runOrder141

namespace Order141
def rule := Lift.literal 135 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 106, 108, 109, 110, 111, 114, 116, 123, 125, 128, 129, 130, 131, 132]
def split : Second.Split 10 := ⟨6,5,1,1,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000000000000000100200000100000100200300400500600000100000100200000000000000100000100200300400500600000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 106, 108, 109, 110, 111, 114, 116, 123, 125, 128, 129, 130, 131, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 106, 108, 109, 110, 111, 114, 116, 123, 125, 128, 129, 130, 131, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 3827 (start 14) gridOrder141 := runOrder141

theorem grid : Lift.gate 136 13 14 frame split 29327
    (Carrier.stop 136 schedule gridOrder141) = true := by decide +kernel

theorem entered : Lift.Entry rule 29327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-16,29,30⟩ 135 14 29327
    (Carrier.stop 136 schedule gridOrder141) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29327 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 106, 108, 109, 110, 111, 114, 116, 123, 125, 128, 129, 130, 131, 132]

theorem transferred : RawEntry witness split 29327 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29327 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29327+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29327 frame ∧
      Highway (fun i => orbit v (29327+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order141
