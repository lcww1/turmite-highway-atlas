import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x247 183 0xe00f01000000100200300400000000100000100000000000000100000000000100200300000100200300000100000000100200300000000100000100000000000100200300400000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 4881
#last_grid gridRef15x247 runRef15x247

namespace Ref15x247
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 140, 141, 142, 144, 146, 147, 151, 152, 154, 158, 162, 163, 164, 166, 167, 168, 169, 171, 173, 174, 179]
def split : Second.Split 13 := ⟨9,6,4,1,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xe00f01000000100200300400000000100000100000000000000100000000000100200300000100200300000100000000100200300000000100000100000000000100200300400000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 140, 141, 142, 144, 146, 147, 151, 152, 154, 158, 162, 163, 164, 166, 167, 168, 169, 171, 173, 174, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 140, 141, 142, 144, 146, 147, 151, 152, 154, 158, 162, 163, 164, 166, 167, 168, 169, 171, 173, 174, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4881 (start 22) gridRef15x247 := runRef15x247

theorem grid : Lift.gate 183 13 22 frame split 41947
    (Carrier.stop 183 schedule gridRef15x247) = true := by decide +kernel

theorem entered : Lift.Entry rule 41947 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,39,32⟩ 182 22 41947
    (Carrier.stop 183 schedule gridRef15x247) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41947 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41947 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 140, 141, 142, 144, 146, 147, 151, 152, 154, 158, 162, 163, 164, 166, 167, 168, 169, 171, 173, 174, 179]

theorem transferred : RawEntry witness split 41947 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41947 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41947 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41947) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41947+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41947) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41947 frame ∧
      Highway (fun i => orbit v (41947+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x247
