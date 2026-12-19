import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x270 234 0xe00000100000100200000100200300000000100000000000100000100000000100000000000100200300400500000100000000100200300400000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 23812
#last_grid gridRef15x270 runRef15x270

namespace Ref15x270
def rule := Lift.literal 233 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 200, 201, 203, 209, 210, 211, 213, 214, 216, 218, 219, 220, 222, 223, 227, 230, 232]
def split : Second.Split 13 := ⟨9,4,9,1,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-20),.south⟩
def schedule := 0xe00000100000100200000100200300000000100000000000100000100000000100000000000100200300400500000100000000100200300400000000000100000100200300000100000100000100200300400500000000000100200300400500000100000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 200, 201, 203, 209, 210, 211, 213, 214, 216, 218, 219, 220, 222, 223, 227, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=233) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 200, 201, 203, 209, 210, 211, 213, 214, 216, 218, 219, 220, 222, 223, 227, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 23812 (start 19) gridRef15x270 := runRef15x270

theorem grid : Lift.gate 234 17 19 frame split 126321
    (Carrier.stop 234 schedule gridRef15x270) = true := by decide +kernel

theorem entered : Lift.Entry rule 126321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,41,56⟩ 233 19 126321
    (Carrier.stop 234 schedule gridRef15x270) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 126321 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 126321 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 169, 175, 176, 177, 183, 185, 187, 191, 193, 194, 195, 200, 201, 203, 209, 210, 211, 213, 214, 216, 218, 219, 220, 222, 223, 227, 230, 232]

theorem transferred : RawEntry witness split 126321 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 126321 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 126321 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=126321) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (126321+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=126321) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 126321 frame ∧
      Highway (fun i => orbit v (126321+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x270
