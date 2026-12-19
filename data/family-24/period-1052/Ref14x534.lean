import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x534 206 0xd00e00f00000100000100200300000000000100200300400000100200300000000000000000100200300400000000000100000100200300400000000000100000100200300000100000100200000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 7563
#last_grid gridRef14x534 runRef14x534

namespace Ref14x534
def rule := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 157, 159, 163, 165, 166, 167, 172, 174, 175, 176, 181, 182, 183, 184, 185, 189, 194, 195, 196, 200, 202]
def split : Second.Split 12 := ⟨3,8,1,6,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00f00000100000100200300000000000100200300400000100200300000000000000000100200300400000000000100000100200300400000000000100000100200300000100000100200000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 157, 159, 163, 165, 166, 167, 172, 174, 175, 176, 181, 182, 183, 184, 185, 189, 194, 195, 196, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 157, 159, 163, 165, 166, 167, 172, 174, 175, 176, 181, 182, 183, 184, 185, 189, 194, 195, 196, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 7563 (start 17) gridRef14x534 := runRef14x534

theorem grid : Lift.gate 206 22 17 frame split 58104
    (Carrier.stop 206 schedule gridRef14x534) = true := by decide +kernel

theorem entered : Lift.Entry rule 58104 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,39,34⟩ 205 17 58104
    (Carrier.stop 206 schedule gridRef14x534) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58104 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58104 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 157, 159, 163, 165, 166, 167, 172, 174, 175, 176, 181, 182, 183, 184, 185, 189, 194, 195, 196, 200, 202]

theorem transferred : RawEntry witness split 58104 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58104 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58104 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58104) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58104+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58104) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58104 frame ∧
      Highway (fun i => orbit v (58104+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x534
