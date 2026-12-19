import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x710 221 0x1000000000000000000000000000000000100000100200000100000000100200000100000000000100000000000100000100000100200000100000000100000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 12496
#last_grid gridRef17x710 runRef17x710

namespace Ref17x710
def rule := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 181, 182, 184, 187, 189, 191, 192, 193, 195, 196, 197, 199, 202, 203, 205, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]
def split : Second.Split 15 := ⟨9,11,9,3,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000000000000000000000000000000100000100200000100000000100200000100000000000100000000000100000100000100200000100000000100000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 181, 182, 184, 187, 189, 191, 192, 193, 195, 196, 197, 199, 202, 203, 205, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=220) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 181, 182, 184, 187, 189, 191, 192, 193, 195, 196, 197, 199, 202, 203, 205, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 12496 (start 24) gridRef17x710 := runRef17x710

theorem grid : Lift.gate 221 13 24 frame split 102233
    (Carrier.stop 221 schedule gridRef17x710) = true := by decide +kernel

theorem entered : Lift.Entry rule 102233 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-21,43,47⟩ 220 24 102233
    (Carrier.stop 221 schedule gridRef17x710) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102233 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102233 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 181, 182, 184, 187, 189, 191, 192, 193, 195, 196, 197, 199, 202, 203, 205, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 102233 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102233 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102233 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102233) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102233+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102233) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102233 frame ∧
      Highway (fun i => orbit v (102233+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x710
