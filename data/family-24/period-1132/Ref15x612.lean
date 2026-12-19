import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x612 236 0xe00f00000000100000000100000000100200000000000100000100200000000000000100000000000000100200300000000000100200000100200000100200300400500600000000100000000100000100000100000100200300000000000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 9778
#last_grid gridRef15x612 runRef15x612

namespace Ref15x612
def rule := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 174, 175, 179, 181, 183, 185, 186, 188, 189, 196, 199, 202, 203, 204, 208, 209, 210, 211, 213, 214, 215, 216, 219, 221, 222, 223, 226, 227, 229, 230, 232, 233]
def split : Second.Split 13 := ⟨7,4,3,3,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00f00000000100000000100000000100200000000000100000100200000000000000100000000000000100200300000000000100200000100200000100200300400500600000000100000000100000100000100000100200300000000000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 174, 175, 179, 181, 183, 185, 186, 188, 189, 196, 199, 202, 203, 204, 208, 209, 210, 211, 213, 214, 215, 216, 219, 221, 222, 223, 226, 227, 229, 230, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 174, 175, 179, 181, 183, 185, 186, 188, 189, 196, 199, 202, 203, 204, 208, 209, 210, 211, 213, 214, 215, 216, 219, 221, 222, 223, 226, 227, 229, 230, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 9778 (start 21) gridRef15x612 := runRef15x612

theorem grid : Lift.gate 236 13 21 frame split 64657
    (Carrier.stop 236 schedule gridRef15x612) = true := by decide +kernel

theorem entered : Lift.Entry rule 64657 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,37,40⟩ 235 21 64657
    (Carrier.stop 236 schedule gridRef15x612) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64657 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64657 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 174, 175, 179, 181, 183, 185, 186, 188, 189, 196, 199, 202, 203, 204, 208, 209, 210, 211, 213, 214, 215, 216, 219, 221, 222, 223, 226, 227, 229, 230, 232, 233]

theorem transferred : RawEntry witness split 64657 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64657 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64657 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64657) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64657+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64657) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64657 frame ∧
      Highway (fun i => orbit v (64657+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x612
