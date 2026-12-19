import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x348 196 0xc00000100000000000000100200000000000000000000100200300400500000100000100200300400000100200000100000000000100000000000100000100000000100200000100200300000100200000000100200300400500000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 7255
#last_grid gridRef13x348 runRef13x348

namespace Ref13x348
def rule := Lift.literal 195 [11, 24, 37, 50, 63, 75, 76, 77, 85, 88, 91, 93, 95, 97, 98, 101, 104, 117, 130, 135, 141, 142, 145, 149, 152, 153, 155, 157, 158, 159, 161, 162, 163, 165, 168, 173, 175, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 194]
def split : Second.Split 11 := ⟨2,9,0,6,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xc00000100000000000000100200000000000000000000100200300400500000100000100200300400000100200000100000000000100000000000100000100000000100200000100200300000100200000000100200300400500000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 85, 88, 91, 93, 95, 97, 98, 101, 104, 117, 130, 135, 141, 142, 145, 149, 152, 153, 155, 157, 158, 159, 161, 162, 163, 165, 168, 173, 175, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 85, 88, 91, 93, 95, 97, 98, 101, 104, 117, 130, 135, 141, 142, 145, 149, 152, 153, 155, 157, 158, 159, 161, 162, 163, 165, 168, 173, 175, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 7255 (start 29) gridRef13x348 := runRef13x348

theorem grid : Lift.gate 196 33 29 frame split 74960
    (Carrier.stop 196 schedule gridRef13x348) = true := by decide +kernel

theorem entered : Lift.Entry rule 74960 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-29,51,45⟩ 195 29 74960
    (Carrier.stop 196 schedule gridRef13x348) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74960 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74960 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [11, 24, 37, 50, 63, 75, 76, 77, 85, 88, 91, 93, 95, 97, 98, 101, 104, 117, 130, 135, 141, 142, 145, 149, 152, 153, 155, 157, 158, 159, 161, 162, 163, 165, 168, 173, 175, 181, 182, 183, 184, 185, 186, 189, 190, 191, 192, 194]

theorem transferred : RawEntry witness split 74960 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74960 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74960 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74960) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74960+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74960) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74960 frame ∧
      Highway (fun i => orbit v (74960+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x348
