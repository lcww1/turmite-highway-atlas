import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1110 232 0xf00000100000100200000000100200000100200000000000000100000000000000100000100200000100000100000000100000100000100200000000100200300000100200000100200300400000000100200300000000000000100000000100200000100200000100000000000000100000000100200000100000000000000100200300400000000000100000000100000100000000100200000100000100000100000100000100200300400500000100200300400500000000000000100200300000100000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 14 "" 16384 8955
#last_grid gridRef16x1110 runRef16x1110

namespace Ref16x1110
def rule := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 188, 192, 193, 196, 198, 200, 201, 203, 205, 208, 210, 211, 212, 213, 215, 216, 217, 218, 221, 224, 225, 228, 230]
def split : Second.Split 14 := ⟨6,3,14,5,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,11),.west⟩
def schedule := 0xf00000100000100200000000100200000100200000000000000100000000000000100000100200000100000100000000100000100000100200000000100200300000100200000100200300400000000100200300000000000000100000000100200000100200000100000000000000100000000100200000100000000000000100200300400000000000100000000100000100000000100200000100000100000100000100000100200300400500000100200300400500000000000000100200300000100000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 188, 192, 193, 196, 198, 200, 201, 203, 205, 208, 210, 211, 212, 213, 215, 216, 217, 218, 221, 224, 225, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 188, 192, 193, 196, 198, 200, 201, 203, 205, 208, 210, 211, 212, 213, 215, 216, 217, 218, 221, 224, 225, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 8955 (start 14) gridRef16x1110 := runRef16x1110

theorem grid : Lift.gate 232 33 14 frame split 84110
    (Carrier.stop 232 schedule gridRef16x1110) = true := by decide +kernel

theorem entered : Lift.Entry rule 84110 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,41,48⟩ 231 14 84110
    (Carrier.stop 232 schedule gridRef16x1110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84110 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84110 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 188, 192, 193, 196, 198, 200, 201, 203, 205, 208, 210, 211, 212, 213, 215, 216, 217, 218, 221, 224, 225, 228, 230]

theorem transferred : RawEntry witness split 84110 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84110 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84110 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84110) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84110+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=84110) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84110 frame ∧
      Highway (fun i => orbit v (84110+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1110
