import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1238 207 0x1000000000100000000100200300000000000000100000000100000100000000100200300000000100000100200300400500000100200300000000100000100200000100200300000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 5226
#last_grid gridRef17x1238 runRef17x1238

namespace Ref17x1238
def rule := Lift.literal 206 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 166, 168, 169, 173, 179, 181, 182, 186, 187, 189, 191, 192, 194, 195, 196, 197, 201, 202, 204, 205]
def split : Second.Split 15 := ⟨7,6,9,5,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000000100000000100200300000000000000100000000100000100000000100200300000000100000100200300400500000100200300000000100000100200000100200300000000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 166, 168, 169, 173, 179, 181, 182, 186, 187, 189, 191, 192, 194, 195, 196, 197, 201, 202, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=206) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 166, 168, 169, 173, 179, 181, 182, 186, 187, 189, 191, 192, 194, 195, 196, 197, 201, 202, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 5226 (start 19) gridRef17x1238 := runRef17x1238

theorem grid : Lift.gate 207 18 19 frame split 63257
    (Carrier.stop 207 schedule gridRef17x1238) = true := by decide +kernel

theorem entered : Lift.Entry rule 63257 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-24,37,49⟩ 206 19 63257
    (Carrier.stop 207 schedule gridRef17x1238) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63257 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63257 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 159, 163, 166, 168, 169, 173, 179, 181, 182, 186, 187, 189, 191, 192, 194, 195, 196, 197, 201, 202, 204, 205]

theorem transferred : RawEntry witness split 63257 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63257 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63257 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=63257) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63257+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=63257) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63257 frame ∧
      Highway (fun i => orbit v (63257+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1238
