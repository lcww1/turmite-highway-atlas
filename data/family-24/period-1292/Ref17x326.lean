import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x326 246 0x1001101201301400000100000100200300400000000000100000100200300400000000000000000100200300000000000000000100200300000100200300000100200300400000100000100200300000100200000100000000000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 14618
#last_grid gridRef17x326 runRef17x326

namespace Ref17x326
def rule := Lift.literal 245 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 197, 199, 204, 208, 212, 213, 214, 215, 216, 220, 221, 222, 223, 224, 229, 231, 232, 233, 238, 240]
def split : Second.Split 15 := ⟨11,7,9,1,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101201301400000100000100200300400000000000100000100200300400000000000000000100200300000000000000000100200300000100200300000100200300400000100000100200300000100200000100000000000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 197, 199, 204, 208, 212, 213, 214, 215, 216, 220, 221, 222, 223, 224, 229, 231, 232, 233, 238, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 197, 199, 204, 208, 212, 213, 214, 215, 216, 220, 221, 222, 223, 224, 229, 231, 232, 233, 238, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 14618 (start 23) gridRef17x326 := runRef17x326

theorem grid : Lift.gate 246 13 23 frame split 107529
    (Carrier.stop 246 schedule gridRef17x326) = true := by decide +kernel

theorem entered : Lift.Entry rule 107529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,40,49⟩ 245 23 107529
    (Carrier.stop 246 schedule gridRef17x326) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 107529 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 107529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 197, 199, 204, 208, 212, 213, 214, 215, 216, 220, 221, 222, 223, 224, 229, 231, 232, 233, 238, 240]

theorem transferred : RawEntry witness split 107529 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 107529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 107529 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=107529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (107529+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=107529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 107529 frame ∧
      Highway (fun i => orbit v (107529+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x326
