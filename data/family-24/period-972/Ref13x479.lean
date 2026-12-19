import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x479 126 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100000000000000100200300000100000100000000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 1965
#last_grid gridRef13x479 runRef13x479

namespace Ref13x479
def rule := Lift.literal 125 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 91, 93, 95, 99, 100, 101, 102, 104, 117]
def split : Second.Split 11 := ⟨3,9,11,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100000000000000100200300000100000100000000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 91, 93, 95, 99, 100, 101, 102, 104, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=125) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 91, 93, 95, 99, 100, 101, 102, 104, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 1965 (start 12) gridRef13x479 := runRef13x479

theorem grid : Lift.gate 126 13 12 frame split 22211
    (Carrier.stop 126 schedule gridRef13x479) = true := by decide +kernel

theorem entered : Lift.Entry rule 22211 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,28⟩ 125 12 22211
    (Carrier.stop 126 schedule gridRef13x479) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22211 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22211 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 91, 93, 95, 99, 100, 101, 102, 104]

theorem transferred : RawEntry witness split 22211 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22211 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22211 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22211) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22211+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22211) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22211 frame ∧
      Highway (fun i => orbit v (22211+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x479
