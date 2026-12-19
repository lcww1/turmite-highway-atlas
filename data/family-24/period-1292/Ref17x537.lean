import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x537 217 0x1001101201301400000000100200000100200000000000000000100200000100200300000000000100000000000100000000000100200000100200300000000000100200000100200300000100000000100200300400000100200000000000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 7237
#last_grid gridRef17x537 runRef17x537

namespace Ref17x537
def rule := Lift.literal 216 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 159, 164, 165, 167, 171, 174, 175, 176, 180, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 200, 201, 202, 203, 204, 207, 210, 211]
def split : Second.Split 15 := ⟨10,8,6,2,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001101201301400000000100200000100200000000000000000100200000100200300000000000100000000000100000000000100200000100200300000000000100200000100200300000100000000100200300400000100200000000000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 159, 164, 165, 167, 171, 174, 175, 176, 180, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 200, 201, 202, 203, 204, 207, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 159, 164, 165, 167, 171, 174, 175, 176, 180, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 200, 201, 202, 203, 204, 207, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 7237 (start 19) gridRef17x537 := runRef17x537

theorem grid : Lift.gate 217 13 19 frame split 68511
    (Carrier.stop 217 schedule gridRef17x537) = true := by decide +kernel

theorem entered : Lift.Entry rule 68511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,41,47⟩ 216 19 68511
    (Carrier.stop 217 schedule gridRef17x537) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68511 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68511 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 159, 164, 165, 167, 171, 174, 175, 176, 180, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 200, 201, 202, 203, 204, 207, 210, 211]

theorem transferred : RawEntry witness split 68511 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68511 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68511 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68511) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68511+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68511) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68511 frame ∧
      Highway (fun i => orbit v (68511+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x537
