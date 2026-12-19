import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder381 148 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000100200000100000100000000000000000100000100200300000000000100000000100000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 26 "" 16384 10228
#last_grid gridOrder381 runOrder381

namespace Order381
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 72, 74, 75, 77, 78, 79, 83, 85, 86, 87, 88, 89, 91, 93, 96, 97, 98, 99, 110, 122, 134, 146]
def split : Second.Split 10 := ⟨4,1,3,3,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-12),.south⟩
def schedule := 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000100200000100000100000000000000000100000100200300000000000100000000100000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 72, 74, 75, 77, 78, 79, 83, 85, 86, 87, 88, 89, 91, 93, 96, 97, 98, 99, 110, 122, 134, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 72, 74, 75, 77, 78, 79, 83, 85, 86, 87, 88, 89, 91, 93, 96, 97, 98, 99, 110, 122, 134, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 10228 (start 26) gridOrder381 := runOrder381

theorem grid : Lift.gate 148 15 26 frame split 75949
    (Carrier.stop 148 schedule gridOrder381) = true := by decide +kernel

theorem entered : Lift.Entry rule 75949 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,45,45⟩ 147 26 75949
    (Carrier.stop 148 schedule gridOrder381) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75949 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75949 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 72, 74, 75, 77, 78, 79, 83, 85, 86, 87, 88, 89, 91, 93, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 75949 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75949 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75949 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=75949) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75949+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=75949) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75949 frame ∧
      Highway (fun i => orbit v (75949+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order381
