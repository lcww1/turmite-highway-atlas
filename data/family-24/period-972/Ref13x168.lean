import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x168 134 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000000100200000100000100000000000000100000000100200000000100200000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 37 "" 16384 5635
#last_grid gridRef13x168 runRef13x168

namespace Ref13x168
def rule := Lift.literal 133 [11, 24, 37, 50, 63, 75, 76, 79, 80, 83, 84, 87, 88, 90, 91, 92, 93, 95, 97, 100, 101, 102, 104, 105, 117, 130]
def split : Second.Split 11 := ⟨1,4,0,7,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-30,5),.south⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000000100200000100000100000000000000100000000100200000000100200000000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 80, 83, 84, 87, 88, 90, 91, 92, 93, 95, 97, 100, 101, 102, 104, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=133) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 80, 83, 84, 87, 88, 90, 91, 92, 93, 95, 97, 100, 101, 102, 104, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 5635 (start 37) gridRef13x168 := runRef13x168

theorem grid : Lift.gate 134 28 37 frame split 59299
    (Carrier.stop 134 schedule gridRef13x168) = true := by decide +kernel

theorem entered : Lift.Entry rule 59299 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-33,-11,57,37⟩ 133 37 59299
    (Carrier.stop 134 schedule gridRef13x168) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59299 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59299 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 80, 83, 84, 87, 88, 90, 91, 92, 93, 95, 97, 100, 101, 102, 104, 105]

theorem transferred : RawEntry witness split 59299 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59299 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59299 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59299) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59299+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59299) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59299 frame ∧
      Highway (fun i => orbit v (59299+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x168
