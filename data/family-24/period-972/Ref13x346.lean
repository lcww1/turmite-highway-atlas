import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x346 129 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1397
#last_grid gridRef13x346 runRef13x346

namespace Ref13x346
def rule := Lift.literal 128 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 117]
def split : Second.Split 11 := ⟨2,8,10,6,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=128) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 1397 (start 11) gridRef13x346 := runRef13x346

theorem grid : Lift.gate 129 21 11 frame split 18020
    (Carrier.stop 129 schedule gridRef13x346) = true := by decide +kernel

theorem entered : Lift.Entry rule 18020 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,25⟩ 128 11 18020
    (Carrier.stop 129 schedule gridRef13x346) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18020 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18020 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 84, 85, 86, 89, 91, 92, 96, 97, 99, 103, 105]

theorem transferred : RawEntry witness split 18020 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18020 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18020 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18020) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18020+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=18020) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18020 frame ∧
      Highway (fun i => orbit v (18020+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x346
