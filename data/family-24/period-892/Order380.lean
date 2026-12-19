import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder380 143 0xb00c00d00e00000000100000000100000000100000100000100200300400500000000100000100200000100200300400000000100000100000000000000000000000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3655
#last_grid gridOrder380 runOrder380

namespace Order380
def rule := Lift.literal 142 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 115, 118, 120, 121, 127, 129, 131, 132, 134, 135, 137, 138]
def split : Second.Split 10 := ⟨4,1,4,3,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00e00000000100000000100000000100000100000100200300400500000000100000100200000100200300400000000100000100000000000000000000000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 115, 118, 120, 121, 127, 129, 131, 132, 134, 135, 137, 138]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 115, 118, 120, 121, 127, 129, 131, 132, 134, 135, 137, 138]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 3655 (start 21) gridOrder380 := runOrder380

theorem grid : Lift.gate 143 13 21 frame split 25655
    (Carrier.stop 143 schedule gridOrder380) = true := by decide +kernel

theorem entered : Lift.Entry rule 25655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,32,30⟩ 142 21 25655
    (Carrier.stop 143 schedule gridOrder380) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25655 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25655 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 115, 118, 120, 121, 127, 129, 131, 132, 134, 135, 137, 138]

theorem transferred : RawEntry witness split 25655 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25655 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25655 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25655) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25655+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25655) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25655 frame ∧
      Highway (fun i => orbit v (25655+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order380
