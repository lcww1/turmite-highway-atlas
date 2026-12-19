import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x246 242 0x1000000000000100000100000000100200000100200000000000000000100200300000000100200000100000100200000000000100000100000100000100000100200300400500000000100200000100000000000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 12653
#last_grid gridRef17x246 runRef17x246

namespace Ref17x246
def rule := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 194, 200, 202, 204, 206, 208, 209, 210, 213, 215, 218, 219, 223, 224, 225, 226, 227, 230, 233, 234, 236, 238, 239, 240]
def split : Second.Split 15 := ⟨1,1,6,11,12,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000000100000100000000100200000100200000000000000000100200300000000100200000100000100200000000000100000100000100000100000100200300400500000000100200000100000000000000100000000100000000000100000100000100200000100000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 194, 200, 202, 204, 206, 208, 209, 210, 213, 215, 218, 219, 223, 224, 225, 226, 227, 230, 233, 234, 236, 238, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 194, 200, 202, 204, 206, 208, 209, 210, 213, 215, 218, 219, 223, 224, 225, 226, 227, 230, 233, 234, 236, 238, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 12653 (start 22) gridRef17x246 := runRef17x246

theorem grid : Lift.gate 242 13 22 frame split 95455
    (Carrier.stop 242 schedule gridRef17x246) = true := by decide +kernel

theorem entered : Lift.Entry rule 95455 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,39,46⟩ 241 22 95455
    (Carrier.stop 242 schedule gridRef17x246) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95455 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95455 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 171, 174, 176, 178, 179, 180, 182, 183, 185, 186, 187, 188, 190, 193, 194, 200, 202, 204, 206, 208, 209, 210, 213, 215, 218, 219, 223, 224, 225, 226, 227, 230, 233, 234, 236, 238, 239, 240]

theorem transferred : RawEntry witness split 95455 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95455 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95455 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=95455) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95455+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=95455) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95455 frame ∧
      Highway (fun i => orbit v (95455+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x246
