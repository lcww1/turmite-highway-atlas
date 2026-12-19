import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1321 245 0x1000000100200000000000000000100200300000000000000000000000000000000100200000100200300000000100200000000100200300400500000000000100000100200300000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 17271
#last_grid gridRef17x1321 runRef17x1321

namespace Ref17x1321
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 211, 212, 215, 216, 220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 243]
def split : Second.Split 15 := ⟨7,1,6,5,12,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000100200000000000000000100200300000000000000000000000000000000100200000100200300000000100200000000100200300400500000000000100000100200300000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 211, 212, 215, 216, 220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 211, 212, 215, 216, 220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 17271 (start 21) gridRef17x1321 := runRef17x1321

theorem grid : Lift.gate 245 13 21 frame split 115783
    (Carrier.stop 245 schedule gridRef17x1321) = true := by decide +kernel

theorem entered : Lift.Entry rule 115783 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,41,52⟩ 244 21 115783
    (Carrier.stop 245 schedule gridRef17x1321) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115783 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115783 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 201, 203, 204, 205, 211, 212, 215, 216, 220, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 236, 237, 238, 239, 240, 243]

theorem transferred : RawEntry witness split 115783 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115783 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115783 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115783) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115783+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115783) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115783 frame ∧
      Highway (fun i => orbit v (115783+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1321
