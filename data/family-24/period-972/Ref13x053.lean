import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x053 157 0xc00d00000000100200000100000000100200300000000000000000100000100200000100000100000100000100000100200000100000000100200300000100200300400000100200000000000000000100000100200000000100200000000100000100200300400500600700800000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 6874
#last_grid gridRef13x053 runRef13x053

namespace Ref13x053
def rule := Lift.literal 156 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 143, 147, 148, 150, 153, 154]
def split : Second.Split 11 := ⟨0,4,5,8,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-7),.east⟩
def schedule := 0xc00d00000000100200000100000000100200300000000000000000100000100200000100000100000100000100000100200000100000000100200300000100200300400000100200000000000000000100000100200000000100200000000100000100200300400500600700800000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 143, 147, 148, 150, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=156) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 143, 147, 148, 150, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 6874 (start 23) gridRef13x053 := runRef13x053

theorem grid : Lift.gate 157 26 23 frame split 67874
    (Carrier.stop 157 schedule gridRef13x053) = true := by decide +kernel

theorem entered : Lift.Entry rule 67874 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,46,43⟩ 156 23 67874
    (Carrier.stop 157 schedule gridRef13x053) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67874 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67874 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 83, 92, 94, 95, 98, 99, 102, 104, 105, 106, 107, 108, 111, 116, 120, 121, 123, 126, 128, 130, 132, 134, 137, 139, 140, 141, 142, 143, 147, 148, 150, 153, 154]

theorem transferred : RawEntry witness split 67874 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67874 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67874 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67874) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67874+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67874) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67874 frame ∧
      Highway (fun i => orbit v (67874+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x053
