import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder143 142 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 4315
#last_grid gridOrder143 runOrder143

namespace Order143
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 122, 134]
def split : Second.Split 10 := ⟨6,4,10,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 4315 (start 16) gridOrder143 := runOrder143

theorem grid : Lift.gate 142 13 16 frame split 38483
    (Carrier.stop 142 schedule gridOrder143) = true := by decide +kernel

theorem entered : Lift.Entry rule 38483 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,35,36⟩ 141 16 38483
    (Carrier.stop 142 schedule gridOrder143) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38483 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38483 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96]

theorem transferred : RawEntry witness split 38483 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38483 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38483 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38483) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38483+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38483) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38483 frame ∧
      Highway (fun i => orbit v (38483+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order143
