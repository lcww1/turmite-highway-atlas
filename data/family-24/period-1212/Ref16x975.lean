import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x975 227 0xf00000000000100000000000000000000100200300400500600000000000100200300400000000000100200300400500600700800000100200000000100000100200300400000000100200300000000000000100000000100200000100200000100000000000000100000000100200000100000000000000100200300400000000000100000000100000100000000100200000100000100000100000100000100200300400500000100200300400500000000000000100200300000100000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 15 "" 16384 6823
#last_grid gridRef16x975 runRef16x975

namespace Ref16x975
def rule := Lift.literal 226 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 187, 188, 191, 200, 201, 202, 207, 208, 209, 216, 217, 218, 219, 220, 221, 223, 224, 225]
def split : Second.Split 14 := ⟨6,12,14,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,11),.west⟩
def schedule := 0xf00000000000100000000000000000000100200300400500600000000000100200300400000000000100200300400500600700800000100200000000100000100200300400000000100200300000000000000100000000100200000100200000100000000000000100000000100200000100000000000000100200300400000000000100000000100000100000000100200000100000100000100000100000100200300400500000100200300400500000000000000100200300000100000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 187, 188, 191, 200, 201, 202, 207, 208, 209, 216, 217, 218, 219, 220, 221, 223, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=226) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 187, 188, 191, 200, 201, 202, 207, 208, 209, 216, 217, 218, 219, 220, 221, 223, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 6823 (start 15) gridRef16x975 := runRef16x975

theorem grid : Lift.gate 227 31 15 frame split 75878
    (Carrier.stop 227 schedule gridRef16x975) = true := by decide +kernel

theorem entered : Lift.Entry rule 75878 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,46,46⟩ 226 15 75878
    (Carrier.stop 227 schedule gridRef16x975) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75878 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75878 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [14, 30, 46, 62, 78, 93, 94, 95, 97, 98, 100, 102, 106, 107, 108, 109, 115, 121, 123, 125, 127, 129, 132, 133, 135, 137, 138, 140, 141, 142, 147, 148, 149, 150, 152, 155, 156, 158, 159, 160, 161, 163, 166, 169, 170, 172, 173, 174, 175, 179, 180, 185, 187, 188, 191, 200, 201, 202, 207, 208, 209, 216, 217, 218, 219, 220, 221, 223, 224, 225]

theorem transferred : RawEntry witness split 75878 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75878 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75878 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=75878) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75878+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=75878) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75878 frame ∧
      Highway (fun i => orbit v (75878+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x975
