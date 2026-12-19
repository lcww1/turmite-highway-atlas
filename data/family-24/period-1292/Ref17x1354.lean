import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1354 245 0x1001100000100000000000100000000000100000100000100000000100000000000100000000000000000100200300400500600000000000000100200000000100200000100000100000000000000100200300400500600700800900a00000000100200300000000100200000100000100000100000000000000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 10830
#last_grid gridRef17x1354 runRef17x1354

namespace Ref17x1354
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 176, 177, 181, 182, 193, 194, 195, 196, 198, 200, 203, 204, 207, 208, 209, 210, 217, 218, 219, 220, 221, 223, 224, 225, 227, 228, 230, 232, 234, 235, 236, 238, 239, 240, 242]
def split : Second.Split 15 := ⟨6,0,10,6,13,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001100000100000000000100000000000100000100000100000000100000000000100000000000000000100200300400500600000000000000100200000000100200000100000100000000000000100200300400500600700800900a00000000100200300000000100200000100000100000100000000000000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 176, 177, 181, 182, 193, 194, 195, 196, 198, 200, 203, 204, 207, 208, 209, 210, 217, 218, 219, 220, 221, 223, 224, 225, 227, 228, 230, 232, 234, 235, 236, 238, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 176, 177, 181, 182, 193, 194, 195, 196, 198, 200, 203, 204, 207, 208, 209, 210, 217, 218, 219, 220, 221, 223, 224, 225, 227, 228, 230, 232, 234, 235, 236, 238, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 10830 (start 19) gridRef17x1354 := runRef17x1354

theorem grid : Lift.gate 245 13 19 frame split 84409
    (Carrier.stop 245 schedule gridRef17x1354) = true := by decide +kernel

theorem entered : Lift.Entry rule 84409 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,38,44⟩ 244 19 84409
    (Carrier.stop 245 schedule gridRef17x1354) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84409 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84409 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 165, 166, 167, 169, 171, 173, 176, 177, 181, 182, 193, 194, 195, 196, 198, 200, 203, 204, 207, 208, 209, 210, 217, 218, 219, 220, 221, 223, 224, 225, 227, 228, 230, 232, 234, 235, 236, 238, 239, 240, 242]

theorem transferred : RawEntry witness split 84409 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84409 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84409 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84409) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84409+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84409) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84409 frame ∧
      Highway (fun i => orbit v (84409+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1354
