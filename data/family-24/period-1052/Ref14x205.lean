import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x205 232 0xd00e00f01000000000000000000000000000000000000000000000000100000100200000100000100200300400000000000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 14820
#last_grid gridRef14x205 runRef14x205

namespace Ref14x205
def rule := Lift.literal 231 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 200, 201, 206, 208, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]
def split : Second.Split 12 := ⟨1,4,10,8,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f01000000000000000000000000000000000000000000000000100000100200000100000100200300400000000000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 200, 201, 206, 208, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 200, 201, 206, 208, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 14820 (start 24) gridRef14x205 := runRef14x205

theorem grid : Lift.gate 232 13 24 frame split 101445
    (Carrier.stop 232 schedule gridRef14x205) = true := by decide +kernel

theorem entered : Lift.Entry rule 101445 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-19,55,44⟩ 231 24 101445
    (Carrier.stop 232 schedule gridRef14x205) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101445 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101445 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 200, 201, 206, 208, 211, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]

theorem transferred : RawEntry witness split 101445 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101445 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101445 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=101445) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101445+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=101445) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101445 frame ∧
      Highway (fun i => orbit v (101445+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x205
