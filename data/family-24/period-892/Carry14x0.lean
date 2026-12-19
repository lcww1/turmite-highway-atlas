import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry14x0 229 0xd00e00f00000000100200000000100200000100200300000000100000000100200000000100000100000000000000000000000100200300400000100200300000000100000100000000000000000100000100000000000000100000000100000100200300400500600700800000100000000000000100000000000000100200300000000000100200000100200300400000000100200000100000100200300000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5713
#last_grid gridCarry14x0 runCarry14x0

namespace Carry14x0
def rule := Lift.literal 228 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 122, 126, 128, 131, 132, 137, 140, 141, 142, 146, 147, 148, 149, 151, 152, 153, 154, 156, 165, 167, 168, 170, 171, 172, 173, 175, 177, 178, 179, 180, 181, 183, 185, 186, 190, 195, 196, 197, 198, 199, 200, 201, 203, 205, 206, 209, 210, 212, 213, 217, 220, 221, 224, 225]
def split : Second.Split 12 := ⟨9,8,1,0,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,4),.north⟩
def schedule := 0xd00e00f00000000100200000000100200000100200300000000100000000100200000000100000100000000000000000000000100200300400000100200300000000100000100000000000000000100000100000000000000100000000100000100200300400500600700800000100000000000000100000000000000100200300000000000100200000100200300400000000100200000100000100200300000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 122, 126, 128, 131, 132, 137, 140, 141, 142, 146, 147, 148, 149, 151, 152, 153, 154, 156, 165, 167, 168, 170, 171, 172, 173, 175, 177, 178, 179, 180, 181, 183, 185, 186, 190, 195, 196, 197, 198, 199, 200, 201, 203, 205, 206, 209, 210, 212, 213, 217, 220, 221, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=228) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 122, 126, 128, 131, 132, 137, 140, 141, 142, 146, 147, 148, 149, 151, 152, 153, 154, 156, 165, 167, 168, 170, 171, 172, 173, 175, 177, 178, 179, 180, 181, 183, 185, 186, 190, 195, 196, 197, 198, 199, 200, 201, 203, 205, 206, 209, 210, 212, 213, 217, 220, 221, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 5713 (start 16) gridCarry14x0 := runCarry14x0

theorem grid : Lift.gate 229 19 16 frame split 55565
    (Carrier.stop 229 schedule gridCarry14x0) = true := by decide +kernel

theorem entered : Lift.Entry rule 55565 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-29,35,41⟩ 228 16 55565
    (Carrier.stop 229 schedule gridCarry14x0) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55565 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55565 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 122, 126, 128, 131, 132, 137, 140, 141, 142, 146, 147, 148, 149, 151, 152, 153, 154, 156, 165, 167, 168, 170, 171, 172, 173, 175, 177, 178, 179, 180, 181, 183, 185, 186, 190, 195, 196, 197, 198, 199, 200, 201, 203, 205, 206, 209, 210, 212, 213, 217, 220, 221, 224, 225]

theorem transferred : RawEntry witness split 55565 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55565 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55565 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55565) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55565+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=55565) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55565 frame ∧
      Highway (fun i => orbit v (55565+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry14x0
