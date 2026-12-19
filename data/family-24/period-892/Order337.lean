import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder337 153 0xb00c00d00e00000100000100200300400500600000100000100200300400500000100200000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 26 "" 16384 6920
#last_grid gridOrder337 runOrder337

namespace Order337
def rule := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 139, 146, 148]
def split : Second.Split 10 := ⟨3,3,7,4,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00e00000100000100200300400500600000100000100200300400500000100200000100200000000000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 139, 146, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 139, 146, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 6920 (start 26) gridOrder337 := runOrder337

theorem grid : Lift.gate 153 13 26 frame split 52777
    (Carrier.stop 153 schedule gridOrder337) = true := by decide +kernel

theorem entered : Lift.Entry rule 52777 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-17,39,40⟩ 152 26 52777
    (Carrier.stop 153 schedule gridOrder337) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52777 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52777 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 124, 125, 128, 131, 137, 139, 146, 148]

theorem transferred : RawEntry witness split 52777 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52777 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52777 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52777) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52777+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52777) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52777 frame ∧
      Highway (fun i => orbit v (52777+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order337
