import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x787 239 0xe00000100000000000000000100000100200000000100000100000100200000000100000100000100000000100000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 15101
#last_grid gridRef15x787 runRef15x787

namespace Ref15x787
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 210, 211, 213, 215, 217, 218, 221, 223, 225, 226, 229, 231, 232, 233, 234, 235, 237]
def split : Second.Split 13 := ⟨6,3,10,4,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000000000000000100000100200000000100000100000100200000000100000100000100000000100000000000000100000000000100000100200000000100000100000000000000100200000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 210, 211, 213, 215, 217, 218, 221, 223, 225, 226, 229, 231, 232, 233, 234, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 210, 211, 213, 215, 217, 218, 221, 223, 225, 226, 229, 231, 232, 233, 234, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 15101 (start 26) gridRef15x787 := runRef15x787

theorem grid : Lift.gate 239 14 26 frame split 103279
    (Carrier.stop 239 schedule gridRef15x787) = true := by decide +kernel

theorem entered : Lift.Entry rule 103279 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,51,43⟩ 238 26 103279
    (Carrier.stop 239 schedule gridRef15x787) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103279 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103279 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 188, 189, 190, 191, 193, 195, 196, 199, 201, 202, 203, 205, 206, 207, 208, 210, 211, 213, 215, 217, 218, 221, 223, 225, 226, 229, 231, 232, 233, 234, 235, 237]

theorem transferred : RawEntry witness split 103279 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103279 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103279 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103279) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103279+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103279) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103279 frame ∧
      Highway (fun i => orbit v (103279+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x787
