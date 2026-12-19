import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x793 233 0xe00f00000100200300400500600700000000100000000100000000000100200000000100200300400000100200000000000100200000000100200000100200300000100000000000000000000100200000100000100000000000100000100200300400500000100200000100000100000100000100000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 13182
#last_grid gridRef15x793 runRef15x793

namespace Ref15x793
def rule := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 171, 173, 174, 175, 177, 179, 182, 183, 184, 185, 186, 187, 189, 193, 196, 197, 200, 201, 202, 205, 210, 211, 214, 215, 216, 218, 219, 221, 222, 230]
def split : Second.Split 13 := ⟨4,8,9,6,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00f00000100200300400500600700000000100000000100000000000100200000000100200300400000100200000000000100200000000100200000100200300000100000000000000000000100200000100000100000000000100000100200300400500000100200000100000100000100000100000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 171, 173, 174, 175, 177, 179, 182, 183, 184, 185, 186, 187, 189, 193, 196, 197, 200, 201, 202, 205, 210, 211, 214, 215, 216, 218, 219, 221, 222, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=232) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 171, 173, 174, 175, 177, 179, 182, 183, 184, 185, 186, 187, 189, 193, 196, 197, 200, 201, 202, 205, 210, 211, 214, 215, 216, 218, 219, 221, 222, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 13182 (start 16) gridRef15x793 := runRef15x793

theorem grid : Lift.gate 233 13 16 frame split 77233
    (Carrier.stop 233 schedule gridRef15x793) = true := by decide +kernel

theorem entered : Lift.Entry rule 77233 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,37,41⟩ 232 16 77233
    (Carrier.stop 233 schedule gridRef15x793) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77233 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77233 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 171, 173, 174, 175, 177, 179, 182, 183, 184, 185, 186, 187, 189, 193, 196, 197, 200, 201, 202, 205, 210, 211, 214, 215, 216, 218, 219, 221, 222, 230]

theorem transferred : RawEntry witness split 77233 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77233 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77233 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=77233) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77233+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=77233) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77233 frame ∧
      Highway (fun i => orbit v (77233+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x793
