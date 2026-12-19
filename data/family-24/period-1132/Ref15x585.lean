import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x585 236 0xe00000000100200000100200000100200300000000000000000000100000000000100000000000000100000100000000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 34 "" 16384 21846
#last_grid gridRef15x585 runRef15x585

namespace Ref15x585
def rule := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 207, 209, 210, 211, 212, 214, 215, 216, 218, 219, 220, 221, 222, 223, 227, 230, 233, 234]
def split : Second.Split 13 := ⟨3,5,11,7,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,21),.north⟩
def schedule := 0xe00000000100200000100200000100200300000000000000000000100000000000100000000000000100000100000000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 207, 209, 210, 211, 212, 214, 215, 216, 218, 219, 220, 221, 222, 223, 227, 230, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=235) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 207, 209, 210, 211, 212, 214, 215, 216, 218, 219, 220, 221, 222, 223, 227, 230, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 21846 (start 34) gridRef15x585 := runRef15x585

theorem grid : Lift.gate 236 13 34 frame split 140979
    (Carrier.stop 236 schedule gridRef15x585) = true := by decide +kernel

theorem entered : Lift.Entry rule 140979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-29,56,52⟩ 235 34 140979
    (Carrier.stop 236 schedule gridRef15x585) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 140979 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 140979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 207, 209, 210, 211, 212, 214, 215, 216, 218, 219, 220, 221, 222, 223, 227, 230, 233, 234]

theorem transferred : RawEntry witness split 140979 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 140979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 140979 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=140979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (140979+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=140979) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 140979 frame ∧
      Highway (fun i => orbit v (140979+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x585
