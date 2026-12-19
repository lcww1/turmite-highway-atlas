import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x224 234 0xd00e00f01001101201301401501601701801901a00000100200000100200300000000100000100000000100000100200300000000000100000100000100000000100000000100200300000000000100200300000000000000000100000000100200000000100200000000100200000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 30 "" 16384 15954
#last_grid gridRef14x224 runRef14x224

namespace Ref14x224
def rule := Lift.literal 233 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 163, 164, 167, 168, 171, 172, 174, 175, 176, 177, 178, 182, 183, 184, 188, 189, 191, 192, 194, 196, 198, 199, 200, 204, 206, 207, 209, 211, 212, 216, 219]
def split : Second.Split 12 := ⟨8,4,9,1,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xd00e00f01001101201301401501601701801901a00000100200000100200300000000100000100000000100000100200300000000000100000100000100000000100000000100200300000000000100200300000000000000000100000000100200000000100200000000100200000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 163, 164, 167, 168, 171, 172, 174, 175, 176, 177, 178, 182, 183, 184, 188, 189, 191, 192, 194, 196, 198, 199, 200, 204, 206, 207, 209, 211, 212, 216, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=233) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 163, 164, 167, 168, 171, 172, 174, 175, 176, 177, 178, 182, 183, 184, 188, 189, 191, 192, 194, 196, 198, 199, 200, 204, 206, 207, 209, 211, 212, 216, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 15954 (start 30) gridRef14x224 := runRef14x224

theorem grid : Lift.gate 234 13 30 frame split 97277
    (Carrier.stop 234 schedule gridRef14x224) = true := by decide +kernel

theorem entered : Lift.Entry rule 97277 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-15,47,41⟩ 233 30 97277
    (Carrier.stop 234 schedule gridRef14x224) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97277 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97277 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 163, 164, 167, 168, 171, 172, 174, 175, 176, 177, 178, 182, 183, 184, 188, 189, 191, 192, 194, 196, 198, 199, 200, 204, 206, 207, 209, 211, 212, 216, 219]

theorem transferred : RawEntry witness split 97277 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97277 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97277 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=97277) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97277+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=97277) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97277 frame ∧
      Highway (fun i => orbit v (97277+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x224
