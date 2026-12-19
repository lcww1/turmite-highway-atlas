import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x169 190 0x1000000000000000000000100000100200000100000100000000100200000100000100000100000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 5292
#last_grid gridRef17x169 runRef17x169

namespace Ref17x169
def rule := Lift.literal 189 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 181, 183, 184, 185, 186, 187, 188]
def split : Second.Split 15 := ⟨0,10,9,12,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000000000000000000100000100200000100000100000000100200000100000100000100000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 181, 183, 184, 185, 186, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=189) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 181, 183, 184, 185, 186, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 5292 (start 19) gridRef17x169 := runRef17x169

theorem grid : Lift.gate 190 13 19 frame split 60045
    (Carrier.stop 190 schedule gridRef17x169) = true := by decide +kernel

theorem entered : Lift.Entry rule 60045 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,34,44⟩ 189 19 60045
    (Carrier.stop 190 schedule gridRef17x169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60045 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60045 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 181, 183, 184, 185, 186, 187, 188]

theorem transferred : RawEntry witness split 60045 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60045 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60045 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60045) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60045+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60045) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60045 frame ∧
      Highway (fun i => orbit v (60045+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x169
