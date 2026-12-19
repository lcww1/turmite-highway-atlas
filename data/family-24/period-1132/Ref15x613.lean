import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x613 227 0xe00f01001101200000100200000100200000100000100200300400500000000000000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 29 "" 16384 20222
#last_grid gridRef15x613 runRef15x613

namespace Ref15x613
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 206, 207, 213, 215, 218, 221]
def split : Second.Split 13 := ⟨3,7,11,7,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,19),.north⟩
def schedule := 0xe00f01001101200000100200000100200000100000100200300400500000000000000100000000100000000000100200000100200300400000100000000000000000000000100000000000000100000100200000100000100200300400000100200000100200300400000100000000100000000100200000000100000100000000100000000000100000100000100200000000100000000000000100000100200300400000100000000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 206, 207, 213, 215, 218, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 206, 207, 213, 215, 218, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 20222 (start 29) gridRef15x613 := runRef15x613

theorem grid : Lift.gate 227 17 29 frame split 134879
    (Carrier.stop 227 schedule gridRef15x613) = true := by decide +kernel

theorem entered : Lift.Entry rule 134879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-31,51,56⟩ 226 29 134879
    (Carrier.stop 227 schedule gridRef15x613) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134879 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 101, 103, 104, 105, 107, 111, 114, 115, 117, 122, 124, 125, 126, 127, 129, 130, 133, 135, 137, 138, 139, 141, 142, 144, 146, 147, 150, 151, 153, 154, 156, 161, 164, 169, 171, 174, 176, 177, 178, 179, 181, 182, 183, 184, 185, 186, 187, 189, 194, 197, 198, 199, 201, 202, 204, 205, 206, 207, 213, 215, 218, 221]

theorem transferred : RawEntry witness split 134879 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134879 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=134879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134879+i)) 1132 (2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=134879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134879 frame ∧
      Highway (fun i => orbit v (134879+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x613
