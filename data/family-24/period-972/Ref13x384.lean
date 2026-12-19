import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x384 126 0xc00d00e00f01001101201300000100200300400500600700800900a00b00000100000000100000100000000000000000100000100200300400000000100200000100000100000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3386
#last_grid gridRef13x384 runRef13x384

namespace Ref13x384
def rule := Lift.literal 125 [11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 83, 86, 87, 92, 94, 95, 96, 97, 98, 100, 102, 103, 105, 117]
def split : Second.Split 11 := ⟨5,7,11,3,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,26),.west⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00000100000000100000100000000000000000100000100200300400000000100200000100000100000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 83, 86, 87, 92, 94, 95, 96, 97, 98, 100, 102, 103, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=125) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 83, 86, 87, 92, 94, 95, 96, 97, 98, 100, 102, 103, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 3386 (start 17) gridRef13x384 := runRef13x384

theorem grid : Lift.gate 126 14 17 frame split 38792
    (Carrier.stop 126 schedule gridRef13x384) = true := by decide +kernel

theorem entered : Lift.Entry rule 38792 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-9,33,38⟩ 125 17 38792
    (Carrier.stop 126 schedule gridRef13x384) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38792 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38792 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 83, 86, 87, 92, 94, 95, 96, 97, 98, 100, 102, 103, 105]

theorem transferred : RawEntry witness split 38792 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38792 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38792 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38792) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38792+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38792) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38792 frame ∧
      Highway (fun i => orbit v (38792+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x384
