import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x534 179 0xc00d00000100200000100000000100200300400500000100200000000100200300400000100200000000000000000000000100000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 5015
#last_grid gridRef13x534 runRef13x534

namespace Ref13x534
def rule := Lift.literal 178 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 160, 161, 164, 170, 171, 173, 176]
def split : Second.Split 11 := ⟨4,5,5,4,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00000100200000100000000100200300400500000100200000000100200300400000100200000000000000000000000100000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 160, 161, 164, 170, 171, 173, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=178) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 160, 161, 164, 170, 171, 173, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 5015 (start 15) gridRef13x534 := runRef13x534

theorem grid : Lift.gate 179 13 15 frame split 33811
    (Carrier.stop 179 schedule gridRef13x534) = true := by decide +kernel

theorem entered : Lift.Entry rule 33811 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,31,29⟩ 178 15 33811
    (Carrier.stop 179 schedule gridRef13x534) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33811 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33811 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 155, 160, 161, 164, 170, 171, 173, 176]

theorem transferred : RawEntry witness split 33811 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33811 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33811 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33811) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33811+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33811) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33811 frame ∧
      Highway (fun i => orbit v (33811+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x534
