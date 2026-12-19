import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x185 193 0x1001100000100000000100200000100000100200300000100000100000000100200000100000100000100000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 5328
#last_grid gridRef17x185 runRef17x185

namespace Ref17x185
def rule := Lift.literal 192 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 182, 184, 187, 188, 190]
def split : Second.Split 15 := ⟨0,11,9,12,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1001100000100000000100200000100000100200300000100000100000000100200000100000100000100000000000000100000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 182, 184, 187, 188, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=192) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 182, 184, 187, 188, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 5328 (start 19) gridRef17x185 := runRef17x185

theorem grid : Lift.gate 193 13 19 frame split 59805
    (Carrier.stop 193 schedule gridRef17x185) = true := by decide +kernel

theorem entered : Lift.Entry rule 59805 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,34,44⟩ 192 19 59805
    (Carrier.stop 193 schedule gridRef17x185) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59805 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59805 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 190 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 174, 176, 178, 182, 184, 187, 188, 190]

theorem transferred : RawEntry witness split 59805 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59805 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59805 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=59805) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59805+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=59805) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59805 frame ∧
      Highway (fun i => orbit v (59805+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x185
