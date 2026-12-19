import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x669 242 0xe00f00000000100200000100200300400000100200000000100000000000000000100000100200300000000100200000100000100000100000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 28 "" 16384 19772
#last_grid gridRef15x669 runRef15x669

namespace Ref15x669
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 206, 208, 210, 213, 214, 218, 220, 221, 222, 223, 224, 226, 227, 230, 235, 238, 239]
def split : Second.Split 13 := ⟨3,11,11,7,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,17),.north⟩
def schedule := 0xe00f00000000100200000100200300400000100200000000100000000000000000100000100200300000000100200000100000100000100000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 206, 208, 210, 213, 214, 218, 220, 221, 222, 223, 224, 226, 227, 230, 235, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 206, 208, 210, 213, 214, 218, 220, 221, 222, 223, 224, 226, 227, 230, 235, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 19772 (start 28) gridRef15x669 := runRef15x669

theorem grid : Lift.gate 242 15 28 frame split 131555
    (Carrier.stop 242 schedule gridRef15x669) = true := by decide +kernel

theorem entered : Lift.Entry rule 131555 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-29,56,50⟩ 241 28 131555
    (Carrier.stop 242 schedule gridRef15x669) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 131555 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 131555 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 206, 208, 210, 213, 214, 218, 220, 221, 222, 223, 224, 226, 227, 230, 235, 238, 239]

theorem transferred : RawEntry witness split 131555 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 131555 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 131555 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=131555) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (131555+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=131555) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 131555 frame ∧
      Highway (fun i => orbit v (131555+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x669
