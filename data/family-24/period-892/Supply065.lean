import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSupply065 164 0xb00c00d00e00f00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100000000100000100200300000000000100000000000000000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 6319
#last_grid gridSupply065 runSupply065

namespace Supply065
def rule := Lift.literal 163 [10, 22, 34, 46, 58, 69, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 90, 92, 93, 95, 96, 97, 98, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨7,3,0,0,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,0),.east⟩
def schedule := 0xb00c00d00e00f00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100000000100000100200300000000000100000000000000000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 90, 92, 93, 95, 96, 97, 98, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 90, 92, 93, 95, 96, 97, 98, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 6319 (start 22) gridSupply065 := runSupply065

theorem grid : Lift.gate 164 33 22 frame split 50708
    (Carrier.stop 164 schedule gridSupply065) = true := by decide +kernel

theorem entered : Lift.Entry rule 50708 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,36,44⟩ 163 22 50708
    (Carrier.stop 164 schedule gridSupply065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50708 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50708 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 90, 92, 93, 95, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 50708 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50708 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50708 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50708) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50708+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=50708) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50708 frame ∧
      Highway (fun i => orbit v (50708+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Supply065
