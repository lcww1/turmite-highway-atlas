import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1110 216 0x1000000100000000100200000100200300000000100200000000000100200300400500000100200000100000100000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 10212
#last_grid gridRef17x1110 runRef17x1110

namespace Ref17x1110
def rule := Lift.literal 215 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 187, 189, 192, 198, 199, 200, 203, 204, 208, 211, 212, 214]
def split : Second.Split 15 := ⟨8,0,9,4,13,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000100000000100200000100200300000000100200000000000100200300400500000100200000100000100000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 187, 189, 192, 198, 199, 200, 203, 204, 208, 211, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 187, 189, 192, 198, 199, 200, 203, 204, 208, 211, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 10212 (start 20) gridRef17x1110 := runRef17x1110

theorem grid : Lift.gate 216 14 20 frame split 86437
    (Carrier.stop 216 schedule gridRef17x1110) = true := by decide +kernel

theorem entered : Lift.Entry rule 86437 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,38,46⟩ 215 20 86437
    (Carrier.stop 216 schedule gridRef17x1110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86437 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86437 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 187, 189, 192, 198, 199, 200, 203, 204, 208, 211, 212, 214]

theorem transferred : RawEntry witness split 86437 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86437 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86437 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86437) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86437+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=86437) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86437 frame ∧
      Highway (fun i => orbit v (86437+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1110
