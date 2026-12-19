import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder014 121 0xb00000100200000000000100200000100000100200300400500600700800900a00b00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3464
#last_grid gridOrder014 runOrder014

namespace Order014
def rule := Lift.literal 120 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 109, 111, 114, 115, 116, 119]
def split : Second.Split 10 := ⟨0,1,3,7,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00000100200000000000100200000100000100200300400500600700800900a00b00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 109, 111, 114, 115, 116, 119]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=120) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 109, 111, 114, 115, 116, 119]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 3464 (start 16) gridOrder014 := runOrder014

theorem grid : Lift.gate 121 15 16 frame split 35490
    (Carrier.stop 121 schedule gridOrder014) = true := by decide +kernel

theorem entered : Lift.Entry rule 35490 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-14,36,34⟩ 120 16 35490
    (Carrier.stop 121 schedule gridOrder014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35490 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35490 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 119 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 109, 111, 114, 115, 116, 119]

theorem transferred : RawEntry witness split 35490 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35490 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35490 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35490) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35490+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35490) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35490 frame ∧
      Highway (fun i => orbit v (35490+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order014
