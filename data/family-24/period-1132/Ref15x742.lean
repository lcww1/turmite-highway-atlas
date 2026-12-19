import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x742 232 0xe00f00000100200300000100000000100000000000100000000100000100200300400000100200000100000000100000000000000100200300400500600700000000000000000100000000100200300000000000100000100200000100200300000000000000000100000000100000100200000100200000000100000000000100200000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 4764
#last_grid gridRef15x742 runRef15x742

namespace Ref15x742
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 155, 158, 160, 161, 163, 164, 165, 166, 167, 171, 174, 176, 177, 178, 182, 183, 185, 186, 187, 188, 189, 197, 198, 199, 200, 202, 203, 205, 208, 213, 215, 216, 218, 219, 220, 222, 223, 225, 229]
def split : Second.Split 13 := ⟨4,5,0,6,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00f00000100200300000100000000100000000000100000000100000100200300400000100200000100000000100000000000000100200300400500600700000000000000000100000000100200300000000000100000100200000100200300000000000000000100000000100000100200000100200000000100000000000100200000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 155, 158, 160, 161, 163, 164, 165, 166, 167, 171, 174, 176, 177, 178, 182, 183, 185, 186, 187, 188, 189, 197, 198, 199, 200, 202, 203, 205, 208, 213, 215, 216, 218, 219, 220, 222, 223, 225, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 155, 158, 160, 161, 163, 164, 165, 166, 167, 171, 174, 176, 177, 178, 182, 183, 185, 186, 187, 188, 189, 197, 198, 199, 200, 202, 203, 205, 208, 213, 215, 216, 218, 219, 220, 222, 223, 225, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 4764 (start 15) gridRef15x742 := runRef15x742

theorem grid : Lift.gate 232 20 15 frame split 42634
    (Carrier.stop 232 schedule gridRef15x742) = true := by decide +kernel

theorem entered : Lift.Entry rule 42634 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,38,35⟩ 231 15 42634
    (Carrier.stop 232 schedule gridRef15x742) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42634 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42634 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 147, 148, 149, 151, 152, 155, 158, 160, 161, 163, 164, 165, 166, 167, 171, 174, 176, 177, 178, 182, 183, 185, 186, 187, 188, 189, 197, 198, 199, 200, 202, 203, 205, 208, 213, 215, 216, 218, 219, 220, 222, 223, 225, 229]

theorem transferred : RawEntry witness split 42634 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42634 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42634 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42634) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42634+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42634) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42634 frame ∧
      Highway (fun i => orbit v (42634+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x742
