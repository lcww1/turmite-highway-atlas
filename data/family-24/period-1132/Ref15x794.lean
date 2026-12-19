import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x794 245 0xe00f01000000000000100000000100200300000100200300400000000100200000000000100200300400500000100000100000100000000000000000100200000000100000000100200000100200300400500600000000000000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 14753
#last_grid gridRef15x794 runRef15x794

namespace Ref15x794
def rule := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 205, 206, 207, 208, 209, 211, 213, 215, 221, 222, 223, 226, 227, 232, 236, 237, 239, 240, 241]
def split : Second.Split 13 := ⟨4,8,10,6,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01000000000000100000000100200300000100200300400000000100200000000000100200300400500000100000100000100000000000000000100200000000100000000100200000100200300400500600000000000000000000100000100000000000100000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 205, 206, 207, 208, 209, 211, 213, 215, 221, 222, 223, 226, 227, 232, 236, 237, 239, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 205, 206, 207, 208, 209, 211, 213, 215, 221, 222, 223, 226, 227, 232, 236, 237, 239, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 14753 (start 23) gridRef15x794 := runRef15x794

theorem grid : Lift.gate 245 14 23 frame split 99231
    (Carrier.stop 245 schedule gridRef15x794) = true := by decide +kernel

theorem entered : Lift.Entry rule 99231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,48,43⟩ 244 23 99231
    (Carrier.stop 245 schedule gridRef15x794) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99231 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 177, 178, 179, 181, 183, 184, 185, 186, 187, 188, 195, 198, 199, 201, 202, 205, 206, 207, 208, 209, 211, 213, 215, 221, 222, 223, 226, 227, 232, 236, 237, 239, 240, 241]

theorem transferred : RawEntry witness split 99231 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99231 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=99231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99231+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=99231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99231 frame ∧
      Highway (fun i => orbit v (99231+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x794
