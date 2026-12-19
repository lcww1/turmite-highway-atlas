import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x501 229 0x1001100000000000000100200000100000100000000100200300000000100200000100000100200000100200300400500600000100200000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 13868
#last_grid gridRef17x501 runRef17x501

namespace Ref17x501
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 202, 205, 207, 210, 211, 215, 216, 218, 220, 223, 224, 225, 226]
def split : Second.Split 15 := ⟨2,3,5,10,10,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001100000000000000100200000100000100000000100200300000000100200000100000100200000100200300400500600000100200000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 202, 205, 207, 210, 211, 215, 216, 218, 220, 223, 224, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 202, 205, 207, 210, 211, 215, 216, 218, 220, 223, 224, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 13868 (start 22) gridRef17x501 := runRef17x501

theorem grid : Lift.gate 229 13 22 frame split 110069
    (Carrier.stop 229 schedule gridRef17x501) = true := by decide +kernel

theorem entered : Lift.Entry rule 110069 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,42,48⟩ 228 22 110069
    (Carrier.stop 229 schedule gridRef17x501) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110069 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110069 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 202, 205, 207, 210, 211, 215, 216, 218, 220, 223, 224, 225, 226]

theorem transferred : RawEntry witness split 110069 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110069 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110069 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=110069) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110069+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=110069) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110069 frame ∧
      Highway (fun i => orbit v (110069+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x501
