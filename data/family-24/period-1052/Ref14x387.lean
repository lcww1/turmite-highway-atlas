import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x387 250 0xd00e00f00000000000100000100200300000100200000100200000100200300000000100000100000100200300000000100200000000100000000000000100200300000000000100200300000000000100200300400500600700000000100200300400500600000000100200300400000100200300000100000000000100200000100200300400500000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 23260
#last_grid gridRef14x387 runRef14x387

namespace Ref14x387
def rule := Lift.literal 249 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 167, 168, 169, 171, 175, 180, 181, 188, 189, 197, 198, 199, 203, 204, 205, 209, 210, 211, 212, 214, 215, 218, 219, 223, 225, 227, 228, 232, 235, 238, 242, 244, 245, 246]
def split : Second.Split 12 := ⟨2,7,10,7,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-18),.south⟩
def schedule := 0xd00e00f00000000000100000100200300000100200000100200000100200300000000100000100000100200300000000100200000000100000000000000100200300000000000100200300000000000100200300400500600700000000100200300400500600000000100200300400000100200300000100000000000100200000100200300400500000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 167, 168, 169, 171, 175, 180, 181, 188, 189, 197, 198, 199, 203, 204, 205, 209, 210, 211, 212, 214, 215, 218, 219, 223, 225, 227, 228, 232, 235, 238, 242, 244, 245, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=249) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 167, 168, 169, 171, 175, 180, 181, 188, 189, 197, 198, 199, 203, 204, 205, 209, 210, 211, 212, 214, 215, 218, 219, 223, 225, 227, 228, 232, 235, 238, 242, 244, 245, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 23260 (start 24) gridRef14x387 := runRef14x387

theorem grid : Lift.gate 250 14 24 frame split 145941
    (Carrier.stop 250 schedule gridRef14x387) = true := by decide +kernel

theorem entered : Lift.Entry rule 145941 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-20,47,58⟩ 249 24 145941
    (Carrier.stop 250 schedule gridRef14x387) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 145941 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 145941 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 167, 168, 169, 171, 175, 180, 181, 188, 189, 197, 198, 199, 203, 204, 205, 209, 210, 211, 212, 214, 215, 218, 219, 223, 225, 227, 228, 232, 235, 238, 242, 244, 245, 246]

theorem transferred : RawEntry witness split 145941 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 145941 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 145941 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=145941) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (145941+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=145941) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 145941 frame ∧
      Highway (fun i => orbit v (145941+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x387
