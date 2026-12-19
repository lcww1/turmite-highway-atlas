import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x358 142 0xc00000000100200000000000000100000000100000100200300400500000000100000100000000100200300400500600700800900a00b00c00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1571
#last_grid gridRef13x358 runRef13x358

namespace Ref13x358
def rule := Lift.literal 141 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 116, 117, 119, 121, 122, 128, 130, 131, 133, 134, 135, 136, 139, 140]
def split : Second.Split 11 := ⟨2,9,10,6,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000100200000000000000100000000100000100200300400500000000100000100000000100200300400500600700800900a00b00c00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 116, 117, 119, 121, 122, 128, 130, 131, 133, 134, 135, 136, 139, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 116, 117, 119, 121, 122, 128, 130, 131, 133, 134, 135, 136, 139, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 1571 (start 11) gridRef13x358 := runRef13x358

theorem grid : Lift.gate 142 21 11 frame split 17892
    (Carrier.stop 142 schedule gridRef13x358) = true := by decide +kernel

theorem entered : Lift.Entry rule 17892 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,24⟩ 141 11 17892
    (Carrier.stop 142 schedule gridRef13x358) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17892 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17892 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 116, 117, 119, 121, 122, 128, 130, 131, 133, 134, 135, 136, 139, 140]

theorem transferred : RawEntry witness split 17892 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17892 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17892 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17892) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17892+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17892) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17892 frame ∧
      Highway (fun i => orbit v (17892+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x358
