import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x252 181 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200000100200300000000000100000100200300000000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 5083
#last_grid gridRef13x252 runRef13x252

namespace Ref13x252
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 89, 93, 95, 96, 97, 101, 104, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨2,1,0,6,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-15),.south⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200000100200300000000000100000100200300000000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 89, 93, 95, 96, 97, 101, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 89, 93, 95, 96, 97, 101, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 5083 (start 25) gridRef13x252 := runRef13x252

theorem grid : Lift.gate 181 15 25 frame split 53539
    (Carrier.stop 181 schedule gridRef13x252) = true := by decide +kernel

theorem entered : Lift.Entry rule 53539 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,40,36⟩ 180 25 53539
    (Carrier.stop 181 schedule gridRef13x252) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53539 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53539 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 89, 93, 95, 96, 97, 101, 104]

theorem transferred : RawEntry witness split 53539 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53539 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53539 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=53539) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53539+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=53539) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53539 frame ∧
      Highway (fun i => orbit v (53539+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x252
