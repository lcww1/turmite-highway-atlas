import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x073 141 0xc00d00e00f00000100200300000100000000100000100000100000100200300400500000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1662
#last_grid gridRef13x073 runRef13x073

namespace Ref13x073
def rule := Lift.literal 140 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 125, 127, 129, 130, 132, 136]
def split : Second.Split 11 := ⟨0,6,1,8,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xc00d00e00f00000100200300000100000000100000100000100000100200300400500000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 125, 127, 129, 130, 132, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=140) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 125, 127, 129, 130, 132, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 1662 (start 11) gridRef13x073 := runRef13x073

theorem grid : Lift.gate 141 20 11 frame split 20210
    (Carrier.stop 141 schedule gridRef13x073) = true := by decide +kernel

theorem entered : Lift.Entry rule 20210 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,28,28⟩ 140 11 20210
    (Carrier.stop 141 schedule gridRef13x073) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20210 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20210 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 125, 127, 129, 130, 132, 136]

theorem transferred : RawEntry witness split 20210 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20210 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20210 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20210) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20210+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20210) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20210 frame ∧
      Highway (fun i => orbit v (20210+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x073
