import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x765 211 0xe00f00000100000100000100000100000000000100200000100000100200000100000000100000100200300400500600000000000100000000000100000000100000100000000100000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 13570
#last_grid gridRef15x765 runRef15x765

namespace Ref15x765
def rule := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 176, 177, 178, 185, 187, 188, 190, 193, 195, 198, 199, 200, 202, 204, 206, 208]
def split : Second.Split 13 := ⟨4,6,9,6,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f00000100000100000100000100000000000100200000100000100200000100000000100000100200300400500600000000000100000000000100000000100000100000000100000000100200300000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 176, 177, 178, 185, 187, 188, 190, 193, 195, 198, 199, 200, 202, 204, 206, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=210) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 176, 177, 178, 185, 187, 188, 190, 193, 195, 198, 199, 200, 202, 204, 206, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 13570 (start 19) gridRef15x765 := runRef15x765

theorem grid : Lift.gate 211 29 19 frame split 103509
    (Carrier.stop 211 schedule gridRef15x765) = true := by decide +kernel

theorem entered : Lift.Entry rule 103509 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-35,46,56⟩ 210 19 103509
    (Carrier.stop 211 schedule gridRef15x765) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103509 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103509 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 161, 162, 164, 165, 167, 169, 170, 172, 173, 174, 176, 177, 178, 185, 187, 188, 190, 193, 195, 198, 199, 200, 202, 204, 206, 208]

theorem transferred : RawEntry witness split 103509 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103509 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103509 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103509) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103509+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=103509) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103509 frame ∧
      Highway (fun i => orbit v (103509+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x765
