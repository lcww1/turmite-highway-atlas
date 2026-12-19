import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1098 248 0x1000000100200000000100000100200000000000100200300400000100000000100000000100200300400500000100000000100200300000000000100200300400500600700000000100000000100000100200300000000000100000100000000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 17202
#last_grid gridRef17x1098 runRef17x1098

namespace Ref17x1098
def rule := Lift.literal 247 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 209, 210, 211, 215, 216, 218, 224, 225, 227, 228, 230, 235, 236, 237, 240, 242, 243, 246]
def split : Second.Split 15 := ⟨8,1,5,4,12,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000100200000000100000100200000000000100200300400000100000000100000000100200300400500000100000000100200300000000000100200300400500600700000000100000000100000100200300000000000100000100000000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 209, 210, 211, 215, 216, 218, 224, 225, 227, 228, 230, 235, 236, 237, 240, 242, 243, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 209, 210, 211, 215, 216, 218, 224, 225, 227, 228, 230, 235, 236, 237, 240, 242, 243, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 17202 (start 27) gridRef17x1098 := runRef17x1098

theorem grid : Lift.gate 248 13 27 frame split 125625
    (Carrier.stop 248 schedule gridRef17x1098) = true := by decide +kernel

theorem entered : Lift.Entry rule 125625 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-19,47,56⟩ 247 27 125625
    (Carrier.stop 248 schedule gridRef17x1098) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125625 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125625 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 209, 210, 211, 215, 216, 218, 224, 225, 227, 228, 230, 235, 236, 237, 240, 242, 243, 246]

theorem transferred : RawEntry witness split 125625 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125625 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125625 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=125625) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125625+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=125625) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125625 frame ∧
      Highway (fun i => orbit v (125625+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1098
