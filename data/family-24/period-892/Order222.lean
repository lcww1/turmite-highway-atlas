import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder222 136 0xb00c00d00e00000100200000000000000000100000000100200000100200300000100000000000100200300000000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2022
#last_grid gridOrder222 runOrder222

namespace Order222
def rule := Lift.literal 135 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 106, 110, 111, 112, 114, 118, 121, 122, 124, 125, 126, 127, 128, 131]
def split : Second.Split 10 := ⟨5,6,8,2,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00c00d00e00000100200000000000000000100000000100200000100200300000100000000000100200300000000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 106, 110, 111, 112, 114, 118, 121, 122, 124, 125, 126, 127, 128, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 106, 110, 111, 112, 114, 118, 121, 122, 124, 125, 126, 127, 128, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 2022 (start 14) gridOrder222 := runOrder222

theorem grid : Lift.gate 136 14 14 frame split 20137
    (Carrier.stop 136 schedule gridOrder222) = true := by decide +kernel

theorem entered : Lift.Entry rule 20137 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-14,25,27⟩ 135 14 20137
    (Carrier.stop 136 schedule gridOrder222) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20137 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20137 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 106, 110, 111, 112, 114, 118, 121, 122, 124, 125, 126, 127, 128, 131]

theorem transferred : RawEntry witness split 20137 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20137 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20137 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20137) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20137+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20137) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20137 frame ∧
      Highway (fun i => orbit v (20137+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order222
