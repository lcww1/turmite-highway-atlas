import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder111 152 0xb00000000000100000000100200000000000000000100000000100200300000000100000000000000100000100000100000100200300000000000000000000000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 4730
#last_grid gridOrder111 runOrder111

namespace Order111
def rule := Lift.literal 151 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 110, 111, 112, 113, 114, 115, 119, 121, 123, 125, 126, 127, 128, 130, 131, 135, 136, 138, 139, 140, 141, 142, 145, 146, 148, 149, 150]
def split : Second.Split 10 := ⟨6,7,9,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xb00000000000100000000100200000000000000000100000000100200300000000100000000000000100000100000100000100200300000000000000000000000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 110, 111, 112, 113, 114, 115, 119, 121, 123, 125, 126, 127, 128, 130, 131, 135, 136, 138, 139, 140, 141, 142, 145, 146, 148, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 110, 111, 112, 113, 114, 115, 119, 121, 123, 125, 126, 127, 128, 130, 131, 135, 136, 138, 139, 140, 141, 142, 145, 146, 148, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4730 (start 18) gridOrder111 := runOrder111

theorem grid : Lift.gate 152 22 18 frame split 38758
    (Carrier.stop 152 schedule gridOrder111) = true := by decide +kernel

theorem entered : Lift.Entry rule 38758 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-15,39,41⟩ 151 18 38758
    (Carrier.stop 152 schedule gridOrder111) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38758 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38758 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 110, 111, 112, 113, 114, 115, 119, 121, 123, 125, 126, 127, 128, 130, 131, 135, 136, 138, 139, 140, 141, 142, 145, 146, 148, 149, 150]

theorem transferred : RawEntry witness split 38758 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38758 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38758 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38758) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38758+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38758) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38758 frame ∧
      Highway (fun i => orbit v (38758+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order111
