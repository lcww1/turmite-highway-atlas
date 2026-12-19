import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder241 126 0xb00c00d00e00f01000000100200000100200300400000000000100200000100200300400000000100000100000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1469
#last_grid gridOrder241 runOrder241

namespace Order241
def rule := Lift.literal 125 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 106, 109, 110, 111, 116, 119]
def split : Second.Split 10 := ⟨2,3,10,5,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01000000100200000100200300400000000000100200000100200300400000000100000100000000000100000000100200000000100000100200000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 106, 109, 110, 111, 116, 119]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 106, 109, 110, 111, 116, 119]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 1469 (start 11) gridOrder241 := runOrder241

theorem grid : Lift.gate 126 13 11 frame split 15443
    (Carrier.stop 126 schedule gridOrder241) = true := by decide +kernel

theorem entered : Lift.Entry rule 15443 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 125 11 15443
    (Carrier.stop 126 schedule gridOrder241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15443 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15443 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 85, 87, 88, 91, 92, 94, 95, 96, 98, 100, 101, 106, 109, 110, 111, 116, 119]

theorem transferred : RawEntry witness split 15443 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15443 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15443 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15443) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15443+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15443) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15443 frame ∧
      Highway (fun i => orbit v (15443+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order241
