import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x041 175 0xc00d00e00000100000100200300400000100000000100200000100000100200000100000100000100000000000000100000000000000100000100200000100000100000100000100000100200000100000000100200300000100200300400000100200000000000000000100000100200000000100200000000100000100200300400500600700800000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 9724
#last_grid gridRef13x041 runRef13x041

namespace Ref13x041
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 144, 145, 146, 147, 149, 151, 153, 156, 158, 161, 162, 164, 169, 171]
def split : Second.Split 11 := ⟨0,3,5,8,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-7),.east⟩
def schedule := 0xc00d00e00000100000100200300400000100000000100200000100000100200000100000100000100000000000000100000000000000100000100200000100000100000100000100000100200000100000000100200300000100200300400000100200000000000000000100000100200000000100200000000100000100200300400500600700800000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 144, 145, 146, 147, 149, 151, 153, 156, 158, 161, 162, 164, 169, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 144, 145, 146, 147, 149, 151, 153, 156, 158, 161, 162, 164, 169, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 9724 (start 30) gridRef13x041 := runRef13x041

theorem grid : Lift.gate 175 26 30 frame split 83462
    (Carrier.stop 175 schedule gridRef13x041) = true := by decide +kernel

theorem entered : Lift.Entry rule 83462 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-21,53,43⟩ 174 30 83462
    (Carrier.stop 175 schedule gridRef13x041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83462 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83462 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 144, 145, 146, 147, 149, 151, 153, 156, 158, 161, 162, 164, 169, 171]

theorem transferred : RawEntry witness split 83462 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83462 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83462 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83462) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83462+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83462) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83462 frame ∧
      Highway (fun i => orbit v (83462+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x041
