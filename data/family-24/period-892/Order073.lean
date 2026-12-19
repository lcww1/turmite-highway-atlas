import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder073 151 0xb00c00000000000100200000000100000000000100000100000000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 9165
#last_grid gridOrder073 runOrder073

namespace Order073
def rule := Lift.literal 150 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 134, 136, 138, 139, 140, 142, 143, 146, 147, 148]
def split : Second.Split 10 := ⟨0,6,7,7,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-14),.east⟩
def schedule := 0xb00c00000000000100200000000100000000000100000100000000100200300000100000000000000000000000000100200000100000100000000000000100000100200000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 134, 136, 138, 139, 140, 142, 143, 146, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 134, 136, 138, 139, 140, 142, 143, 146, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 9165 (start 19) gridOrder073 := runOrder073

theorem grid : Lift.gate 151 15 19 frame split 67556
    (Carrier.stop 151 schedule gridOrder073) = true := by decide +kernel

theorem entered : Lift.Entry rule 67556 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,49,42⟩ 150 19 67556
    (Carrier.stop 151 schedule gridOrder073) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67556 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67556 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 108, 110, 111, 112, 113, 115, 117, 120, 121, 122, 123, 124, 125, 126, 127, 129, 133, 134, 136, 138, 139, 140, 142, 143, 146, 147, 148]

theorem transferred : RawEntry witness split 67556 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67556 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67556 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67556) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67556+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=67556) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67556 frame ∧
      Highway (fun i => orbit v (67556+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order073
