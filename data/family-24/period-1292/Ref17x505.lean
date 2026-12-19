import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x505 221 0x1000000100000000000000100200300400500600700800000000000000000100200000000000100000000000100200300400000100000000000100200300000100200300000000000000100000000100000000000100200300400000000100200300000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 13759
#last_grid gridRef17x505 runRef17x505

namespace Ref17x505
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 159, 160, 165, 166, 167, 169, 170, 172, 173, 174, 175, 179, 183, 184, 185, 187, 192, 193, 194, 196, 197, 198, 201, 202, 203, 204, 205, 214, 215, 216, 217, 219]
def split : Second.Split 15 := ⟨10,10,6,2,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100000000000000100200300400500600700800000000000000000100200000000000100000000000100200300400000100000000000100200300000100200300000000000000100000000100000000000100200300400000000100200300000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 159, 160, 165, 166, 167, 169, 170, 172, 173, 174, 175, 179, 183, 184, 185, 187, 192, 193, 194, 196, 197, 198, 201, 202, 203, 204, 205, 214, 215, 216, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 159, 160, 165, 166, 167, 169, 170, 172, 173, 174, 175, 179, 183, 184, 185, 187, 192, 193, 194, 196, 197, 198, 201, 202, 203, 204, 205, 214, 215, 216, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 13759 (start 19) gridRef17x505 := runRef17x505

theorem grid : Lift.gate 221 15 19 frame split 120319
    (Carrier.stop 221 schedule gridRef17x505) = true := by decide +kernel

theorem entered : Lift.Entry rule 120319 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,51,46⟩ 220 19 120319
    (Carrier.stop 221 schedule gridRef17x505) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 120319 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 120319 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 159, 160, 165, 166, 167, 169, 170, 172, 173, 174, 175, 179, 183, 184, 185, 187, 192, 193, 194, 196, 197, 198, 201, 202, 203, 204, 205, 214, 215, 216, 217, 219]

theorem transferred : RawEntry witness split 120319 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 120319 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 120319 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120319) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (120319+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120319) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 120319 frame ∧
      Highway (fun i => orbit v (120319+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x505
