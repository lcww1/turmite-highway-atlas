import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder316 185 0xb00000000000000000100000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000100200300400500600000000000100000000000000000000100000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 7950
#last_grid gridOrder316 runOrder316

namespace Order316
def rule := Lift.literal 184 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 95, 96, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 177, 179, 180, 181, 182, 183]
def split : Second.Split 10 := ⟨3,1,8,4,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xb00000000000000000100000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000100200300400500600000000000100000000000000000000100000100200000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 95, 96, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 177, 179, 180, 181, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=184) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 95, 96, 110, 122, 134, 146, 158, 169, 170, 171, 173, 174, 177, 179, 180, 181, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7950 (start 18) gridOrder316 := runOrder316

theorem grid : Lift.gate 185 17 18 frame split 62669
    (Carrier.stop 185 schedule gridOrder316) = true := by decide +kernel

theorem entered : Lift.Entry rule 62669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-17,44,41⟩ 184 18 62669
    (Carrier.stop 185 schedule gridOrder316) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62669 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 95, 96]

theorem transferred : RawEntry witness split 62669 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62669 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62669+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62669) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62669 frame ∧
      Highway (fun i => orbit v (62669+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order316
