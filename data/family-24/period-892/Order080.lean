import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder080 124 0xb00c00000100200000100200000100200300000000000100000000100000000100200300400500000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3388
#last_grid gridOrder080 runOrder080

namespace Order080
def rule := Lift.literal 123 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 103, 104, 106, 107, 109, 110, 111, 115, 118, 121]
def split : Second.Split 10 := ⟨0,7,3,7,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00c00000100200000100200000100200300000000000100000000100000000100200300400500000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 103, 104, 106, 107, 109, 110, 111, 115, 118, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=123) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 103, 104, 106, 107, 109, 110, 111, 115, 118, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 3388 (start 16) gridOrder080 := runOrder080

theorem grid : Lift.gate 124 15 16 frame split 35126
    (Carrier.stop 124 schedule gridOrder080) = true := by decide +kernel

theorem entered : Lift.Entry rule 35126 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-14,36,34⟩ 123 16 35126
    (Carrier.stop 124 schedule gridOrder080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35126 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35126 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 103, 104, 106, 107, 109, 110, 111, 115, 118, 121]

theorem transferred : RawEntry witness split 35126 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35126 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35126 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35126) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35126+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35126) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35126 frame ∧
      Highway (fun i => orbit v (35126+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order080
