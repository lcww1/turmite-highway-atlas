import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x335 224 0xd00e00f01000000000000000100000100200000100200000100200000100200000000100000100200300000000100000100000000000000000100200000100200300400000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 7207
#last_grid gridRef14x335 runRef14x335

namespace Ref14x335
def rule := Lift.literal 223 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 192, 194, 195, 199, 201, 202, 205, 208, 211, 214, 216, 217, 218, 219]
def split : Second.Split 12 := ⟨2,3,10,7,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00e00f01000000000000000100000100200000100200000100200000100200000000100000100200300000000100000100000000000000000100200000100200300400000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 192, 194, 195, 199, 201, 202, 205, 208, 211, 214, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=223) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 192, 194, 195, 199, 201, 202, 205, 208, 211, 214, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 7207 (start 17) gridRef14x335 := runRef14x335

theorem grid : Lift.gate 224 13 17 frame split 47907
    (Carrier.stop 224 schedule gridRef14x335) = true := by decide +kernel

theorem entered : Lift.Entry rule 47907 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,35,33⟩ 223 17 47907
    (Carrier.stop 224 schedule gridRef14x335) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47907 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47907 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 183, 186, 187, 188, 189, 190, 192, 194, 195, 199, 201, 202, 205, 208, 211, 214, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 47907 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47907 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47907 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47907) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47907+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47907) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47907 frame ∧
      Highway (fun i => orbit v (47907+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x335
