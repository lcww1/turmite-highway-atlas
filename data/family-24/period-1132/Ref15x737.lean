import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x737 238 0xe00f00000100200000000100200300400000000000000100000000000100200300000100200300400000000000000000000100000100000000100000100000100000000100200000100000000000100000000100200300000000000000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 12390
#last_grid gridRef15x737 runRef15x737

namespace Ref15x737
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 205, 206, 207, 208, 209, 210, 215, 219, 220, 221, 223, 224, 225, 226, 231, 232, 235]
def split : Second.Split 13 := ⟨4,4,9,6,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f00000100200000000100200300400000000000000100000000000100200300000100200300400000000000000000000100000100000000100000100000100000000100200000100000000000100000000100200300000000000000000100000100000100000100200300400500000000000100000000000000000000100000100200300400000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 205, 206, 207, 208, 209, 210, 215, 219, 220, 221, 223, 224, 225, 226, 231, 232, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 205, 206, 207, 208, 209, 210, 215, 219, 220, 221, 223, 224, 225, 226, 231, 232, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 12390 (start 21) gridRef15x737 := runRef15x737

theorem grid : Lift.gate 238 13 21 frame split 89993
    (Carrier.stop 238 schedule gridRef15x737) = true := by decide +kernel

theorem entered : Lift.Entry rule 89993 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,41,51⟩ 237 21 89993
    (Carrier.stop 238 schedule gridRef15x737) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89993 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89993 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 152, 154, 155, 156, 157, 158, 159, 161, 162, 163, 169, 171, 173, 175, 176, 177, 178, 179, 183, 184, 186, 187, 188, 190, 193, 194, 196, 198, 200, 201, 203, 205, 206, 207, 208, 209, 210, 215, 219, 220, 221, 223, 224, 225, 226, 231, 232, 235]

theorem transferred : RawEntry witness split 89993 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89993 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89993 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=89993) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89993+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=89993) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89993 frame ∧
      Highway (fun i => orbit v (89993+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x737
