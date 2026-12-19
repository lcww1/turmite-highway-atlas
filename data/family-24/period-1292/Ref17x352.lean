import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x352 245 0x1001100000000000000100200000000000000000000100000000000000000100000100000100000100000100200300000000100200300000000000100200300000000000100000000000000100200000100200000000100000000100200300400000100200000100200300400500600700000100000100000000000000100000000000100000100000000000000100200000100000000100000000100000100200000100000100200300400500600000000100000000100200000100200300400500600700800000100200300400500600700000000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 12055
#last_grid gridRef17x352 runRef17x352

namespace Ref17x352
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 102, 103, 104, 112, 121, 124, 125, 127, 128, 135, 137, 140, 142, 143, 145, 146, 148, 151, 152, 153, 154, 156, 158, 159, 160, 162, 163, 164, 165, 167, 169, 177, 180, 185, 186, 188, 189, 192, 195, 196, 197, 198, 200, 201, 202, 206, 207, 208, 212, 213, 217, 219, 221, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 235, 236, 239, 240, 241, 242]
def split : Second.Split 15 := ⟨1,8,0,11,5,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-11),.south⟩
def schedule := 0x1001100000000000000100200000000000000000000100000000000000000100000100000100000100000100200300000000100200300000000000100200300000000000100000000000000100200000100200000000100000000100200300400000100200000100200300400500600700000100000100000000000000100000000000100000100000000000000100200000100000000100000000100000100200000100000100200300400500600000000100000000100200000100200300400500600700800000100200300400500600700000000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 102, 103, 104, 112, 121, 124, 125, 127, 128, 135, 137, 140, 142, 143, 145, 146, 148, 151, 152, 153, 154, 156, 158, 159, 160, 162, 163, 164, 165, 167, 169, 177, 180, 185, 186, 188, 189, 192, 195, 196, 197, 198, 200, 201, 202, 206, 207, 208, 212, 213, 217, 219, 221, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 235, 236, 239, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 102, 103, 104, 112, 121, 124, 125, 127, 128, 135, 137, 140, 142, 143, 145, 146, 148, 151, 152, 153, 154, 156, 158, 159, 160, 162, 163, 164, 165, 167, 169, 177, 180, 185, 186, 188, 189, 192, 195, 196, 197, 198, 200, 201, 202, 206, 207, 208, 212, 213, 217, 219, 221, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 235, 236, 239, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 12055 (start 28) gridRef17x352 := runRef17x352

theorem grid : Lift.gate 245 21 28 frame split 122223
    (Carrier.stop 245 schedule gridRef17x352) = true := by decide +kernel

theorem entered : Lift.Entry rule 122223 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-20,46,55⟩ 244 28 122223
    (Carrier.stop 245 schedule gridRef17x352) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122223 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122223 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 102, 103, 104, 112, 121, 124, 125, 127, 128, 135, 137, 140, 142, 143, 145, 146, 148, 151, 152, 153, 154, 156, 158, 159, 160, 162, 163, 164, 165, 167, 169, 177, 180, 185, 186, 188, 189, 192, 195, 196, 197, 198, 200, 201, 202, 206, 207, 208, 212, 213, 217, 219, 221, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 235, 236, 239, 240, 241, 242]

theorem transferred : RawEntry witness split 122223 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122223 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122223 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=122223) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122223+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=122223) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122223 frame ∧
      Highway (fun i => orbit v (122223+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x352
