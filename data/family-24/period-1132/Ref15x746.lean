import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x746 238 0xe00000000000100200000000100200000000100000100000000000000000000000100000000100000000000100000100000000000100000100200300000100000000000100200300000100000000000100200000000000000000100200300000100200300400500000000100200000100000100000000000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 17413
#last_grid gridRef15x746 runRef15x746

namespace Ref15x746
def rule := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 159, 160, 162, 164, 167, 168, 174, 178, 179, 180, 181, 182, 185, 186, 187, 189, 193, 194, 195, 197, 201, 203, 204, 205, 207, 209, 210, 211, 213, 214, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 230, 231, 234, 235, 236]
def split : Second.Split 13 := ⟨4,5,4,6,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000000100200000000100200000000100000100000000000000000000000100000000100000000000100000100000000000100000100200300000100000000000100200300000100000000000100200000000000000000100200300000100200300400500000000100200000100000100000000000000100200300400500600000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 159, 160, 162, 164, 167, 168, 174, 178, 179, 180, 181, 182, 185, 186, 187, 189, 193, 194, 195, 197, 201, 203, 204, 205, 207, 209, 210, 211, 213, 214, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 230, 231, 234, 235, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=237) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 159, 160, 162, 164, 167, 168, 174, 178, 179, 180, 181, 182, 185, 186, 187, 189, 193, 194, 195, 197, 201, 203, 204, 205, 207, 209, 210, 211, 213, 214, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 230, 231, 234, 235, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 17413 (start 18) gridRef15x746 := runRef15x746

theorem grid : Lift.gate 238 16 18 frame split 114439
    (Carrier.stop 238 schedule gridRef15x746) = true := by decide +kernel

theorem entered : Lift.Entry rule 114439 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,49,49⟩ 237 18 114439
    (Carrier.stop 238 schedule gridRef15x746) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114439 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114439 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 157, 158, 159, 160, 162, 164, 167, 168, 174, 178, 179, 180, 181, 182, 185, 186, 187, 189, 193, 194, 195, 197, 201, 203, 204, 205, 207, 209, 210, 211, 213, 214, 216, 217, 218, 219, 220, 221, 222, 224, 226, 227, 230, 231, 234, 235, 236]

theorem transferred : RawEntry witness split 114439 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114439 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114439 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=114439) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114439+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=114439) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114439 frame ∧
      Highway (fun i => orbit v (114439+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x746
