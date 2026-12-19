import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x196 237 0xd00e00f01001101200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000000000100200300000100200000100000000000100000000100000100000100200300400000000100000100200000100200300000100000100200000000100200300000000100000000100000100000000000000000000100200300000000000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 7932
#last_grid gridRef14x196 runRef14x196

namespace Ref14x196
def rule := Lift.literal 236 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 140, 141, 145, 146, 147, 148, 149, 150, 152, 154, 155, 157, 158, 162, 163, 166, 168, 172, 175, 177, 178, 183, 185, 187, 188, 190, 191, 192, 194, 197, 201, 202, 203, 216, 230]
def split : Second.Split 12 := ⟨1,4,1,8,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01001101200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000000000100200300000100200000100000000000100000000100000100000100200300400000000100000100200000100200300000100000100200000000100200300000000100000000100000100000000000000000000100200300000000000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 140, 141, 145, 146, 147, 148, 149, 150, 152, 154, 155, 157, 158, 162, 163, 166, 168, 172, 175, 177, 178, 183, 185, 187, 188, 190, 191, 192, 194, 197, 201, 202, 203, 216, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=236) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 140, 141, 145, 146, 147, 148, 149, 150, 152, 154, 155, 157, 158, 162, 163, 166, 168, 172, 175, 177, 178, 183, 185, 187, 188, 190, 191, 192, 194, 197, 201, 202, 203, 216, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 7932 (start 28) gridRef14x196 := runRef14x196

theorem grid : Lift.gate 237 13 28 frame split 58773
    (Carrier.stop 237 schedule gridRef14x196) = true := by decide +kernel

theorem entered : Lift.Entry rule 58773 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-21,44,38⟩ 236 28 58773
    (Carrier.stop 237 schedule gridRef14x196) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58773 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58773 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 140, 141, 145, 146, 147, 148, 149, 150, 152, 154, 155, 157, 158, 162, 163, 166, 168, 172, 175, 177, 178, 183, 185, 187, 188, 190, 191, 192, 194, 197, 201, 202, 203]

theorem transferred : RawEntry witness split 58773 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58773 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58773 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58773) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58773+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=58773) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58773 frame ∧
      Highway (fun i => orbit v (58773+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x196
