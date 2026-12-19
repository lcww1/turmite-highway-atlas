import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x886 222 0x1001101200000000000100000000100000100000100000000100200300000100200000000100000100000100200300400000000100000100200300400500600000000000100000100000000100000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 14149
#last_grid gridRef17x886 runRef17x886

namespace Ref17x886
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 172, 173, 175, 177, 178, 179, 186, 188, 189, 194, 196, 198, 199, 202, 206, 207, 209, 211, 213, 214, 216, 217, 218]
def split : Second.Split 15 := ⟨3,13,6,9,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1001101200000000000100000000100000100000100000000100200300000100200000000100000100000100200300400000000100000100200300400500600000000000100000100000000100000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 172, 173, 175, 177, 178, 179, 186, 188, 189, 194, 196, 198, 199, 202, 206, 207, 209, 211, 213, 214, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 172, 173, 175, 177, 178, 179, 186, 188, 189, 194, 196, 198, 199, 202, 206, 207, 209, 211, 213, 214, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 14149 (start 27) gridRef17x886 := runRef17x886

theorem grid : Lift.gate 222 13 27 frame split 109659
    (Carrier.stop 222 schedule gridRef17x886) = true := by decide +kernel

theorem entered : Lift.Entry rule 109659 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-22,47,51⟩ 221 27 109659
    (Carrier.stop 222 schedule gridRef17x886) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109659 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109659 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 172, 173, 175, 177, 178, 179, 186, 188, 189, 194, 196, 198, 199, 202, 206, 207, 209, 211, 213, 214, 216, 217, 218]

theorem transferred : RawEntry witness split 109659 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109659 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109659 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109659) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109659+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109659) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109659 frame ∧
      Highway (fun i => orbit v (109659+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x886
