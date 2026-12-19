import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x393 241 0x1001101200000000000100000100000100200000000000100000100200000000100000100200300000100000000000000000100200000000100000100200300000100200000000000000000000000100200300400000000000100000000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 16318
#last_grid gridRef17x393 runRef17x393

namespace Ref17x393
def rule := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 218, 220, 221, 224, 226, 227, 228, 231, 233, 235, 236, 237]
def split : Second.Split 15 := ⟨1,10,9,11,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1001101200000000000100000100000100200000000000100000100200000000100000100200300000100000000000000000100200000000100000100200300000100200000000000000000000000100200300400000000000100000000100000000000000100000100200300400500600700000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 218, 220, 221, 224, 226, 227, 228, 231, 233, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 218, 220, 221, 224, 226, 227, 228, 231, 233, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 16318 (start 19) gridRef17x393 := runRef17x393

theorem grid : Lift.gate 241 13 19 frame split 108297
    (Carrier.stop 241 schedule gridRef17x393) = true := by decide +kernel

theorem entered : Lift.Entry rule 108297 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,39,50⟩ 240 19 108297
    (Carrier.stop 241 schedule gridRef17x393) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 108297 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 108297 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 172, 174, 175, 176, 177, 179, 180, 182, 183, 184, 189, 190, 191, 192, 193, 194, 195, 198, 202, 204, 205, 208, 209, 210, 211, 212, 214, 218, 220, 221, 224, 226, 227, 228, 231, 233, 235, 236, 237]

theorem transferred : RawEntry witness split 108297 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 108297 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 108297 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=108297) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (108297+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=108297) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 108297 frame ∧
      Highway (fun i => orbit v (108297+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x393
