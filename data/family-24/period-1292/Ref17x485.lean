import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x485 239 0x1000000100200300000000000100000100000000100000100200000100000000100000100200000100200300000100000100000100000100000000100200300400000100200000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 13101
#last_grid gridRef17x485 runRef17x485

namespace Ref17x485
def rule := Lift.literal 238 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 200, 201, 203, 205, 207, 209, 213, 216, 218, 219, 221, 224, 226, 227, 229, 231, 232, 233, 237]
def split : Second.Split 15 := ⟨10,11,10,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000100200300000000000100000100000000100000100200000100000000100000100200000100200300000100000100000100000100000000100200300400000100200000000000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 200, 201, 203, 205, 207, 209, 213, 216, 218, 219, 221, 224, 226, 227, 229, 231, 232, 233, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=238) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 200, 201, 203, 205, 207, 209, 213, 216, 218, 219, 221, 224, 226, 227, 229, 231, 232, 233, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 13101 (start 22) gridRef17x485 := runRef17x485

theorem grid : Lift.gate 239 14 22 frame split 103543
    (Carrier.stop 239 schedule gridRef17x485) = true := by decide +kernel

theorem entered : Lift.Entry rule 103543 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,42,48⟩ 238 22 103543
    (Carrier.stop 239 schedule gridRef17x485) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103543 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103543 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 191, 192, 195, 200, 201, 203, 205, 207, 209, 213, 216, 218, 219, 221, 224, 226, 227, 229, 231, 232, 233, 237]

theorem transferred : RawEntry witness split 103543 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103543 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103543 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103543) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103543+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103543) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103543 frame ∧
      Highway (fun i => orbit v (103543+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x485
