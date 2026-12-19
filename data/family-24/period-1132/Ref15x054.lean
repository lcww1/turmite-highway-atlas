import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x054 190 0xe00f01000000100200000100200300000100000100200300400000000100000100000000000000100200300000100000000100000000000100200000100200000000100200300400500000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2465
#last_grid gridRef15x054 runRef15x054

namespace Ref15x054
def rule := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 146, 147, 150, 153, 154, 155, 157, 158, 160, 164, 165, 166, 167, 169, 171, 172, 177, 179, 183, 186]
def split : Second.Split 13 := ⟨0,3,12,10,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xe00f01000000100200000100200300000100000100200300400000000100000100000000000000100200300000100000000100000000000100200000100200000000100200300400500000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 146, 147, 150, 153, 154, 155, 157, 158, 160, 164, 165, 166, 167, 169, 171, 172, 177, 179, 183, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=189) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 146, 147, 150, 153, 154, 155, 157, 158, 160, 164, 165, 166, 167, 169, 171, 172, 177, 179, 183, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2465 (start 11) gridRef15x054 := runRef15x054

theorem grid : Lift.gate 190 17 11 frame split 29692
    (Carrier.stop 190 schedule gridRef15x054) = true := by decide +kernel

theorem entered : Lift.Entry rule 29692 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,34,33⟩ 189 11 29692
    (Carrier.stop 190 schedule gridRef15x054) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29692 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29692 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 146, 147, 150, 153, 154, 155, 157, 158, 160, 164, 165, 166, 167, 169, 171, 172, 177, 179, 183, 186]

theorem transferred : RawEntry witness split 29692 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29692 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29692 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29692) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29692+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29692) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29692 frame ∧
      Highway (fun i => orbit v (29692+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x054
