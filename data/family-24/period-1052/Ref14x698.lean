import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x698 256 0xd00e00f00000100000100200300400000000000100000000000000000000000100200300400500600000100200000100200000000100200300000000000100000100000100000100200300000100000000000000100200000000100200000100200300400000100000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 13190
#last_grid gridRef14x698 runRef14x698

namespace Ref14x698
def rule := Lift.literal 255 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 240, 241, 243, 244, 245, 250, 252]
def split : Second.Split 12 := ⟨5,1,3,4,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xd00e00f00000100000100200300400000000000100000000000000000000000100200300400500600000100200000100200000000100200300000000000100000100000100000100200300000100000000000000100200000000100200000100200300400000100000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 256 schedule :=
  Lift.checked (k:=255) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 240, 241, 243, 244, 245, 250, 252]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=255) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 240, 241, 243, 244, 245, 250, 252]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 256 schedule 13190 (start 21) gridRef14x698 := runRef14x698

theorem grid : Lift.gate 256 20 21 frame split 111736
    (Carrier.stop 256 schedule gridRef14x698) = true := by decide +kernel

theorem entered : Lift.Entry rule 111736 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-26,48,49⟩ 255 21 111736
    (Carrier.stop 256 schedule gridRef14x698) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111736 ≤ 255 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111736 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 252 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 240, 241, 243, 244, 245, 250, 252]

theorem transferred : RawEntry witness split 111736 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111736 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111736 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=111736) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111736+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=111736) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 255 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111736 frame ∧
      Highway (fun i => orbit v (111736+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=255) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x698
