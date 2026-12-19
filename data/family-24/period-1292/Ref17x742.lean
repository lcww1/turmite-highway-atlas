import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x742 245 0x1000000000000000100000100200000100000000100200300000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00f00000100000000100200000100000100000100200300400500000100200300000100200000000000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 13517
#last_grid gridRef17x742 runRef17x742

namespace Ref17x742
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 171, 172, 175, 179, 185, 187, 189, 192, 193, 195, 211, 223, 224, 225, 226, 228, 232, 233, 235, 238, 240, 241, 242, 243]
def split : Second.Split 15 := ⟨3,4,6,9,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1000000000000000100000100200000100000000100200300000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00f00000100000000100200000100000100000100200300400500000100200300000100200000000000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 171, 172, 175, 179, 185, 187, 189, 192, 193, 195, 211, 223, 224, 225, 226, 228, 232, 233, 235, 238, 240, 241, 242, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 171, 172, 175, 179, 185, 187, 189, 192, 193, 195, 211, 223, 224, 225, 226, 228, 232, 233, 235, 238, 240, 241, 242, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 13517 (start 20) gridRef17x742 := runRef17x742

theorem grid : Lift.gate 245 13 20 frame split 101687
    (Carrier.stop 245 schedule gridRef17x742) = true := by decide +kernel

theorem entered : Lift.Entry rule 101687 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,38,49⟩ 244 20 101687
    (Carrier.stop 245 schedule gridRef17x742) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101687 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101687 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 171, 172, 175, 179, 185, 187, 189, 192, 193, 195, 211, 223, 224, 225, 226, 228, 232, 233, 235, 238, 240, 241, 242, 243]

theorem transferred : RawEntry witness split 101687 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101687 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101687 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101687) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101687+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101687) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101687 frame ∧
      Highway (fun i => orbit v (101687+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x742
