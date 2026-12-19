import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x443 142 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300000000000100200300400000100200300400000000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 2885
#last_grid gridRef13x443 runRef13x443

namespace Ref13x443
def rule := Lift.literal 141 [11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 90, 95, 96, 97, 101, 102, 103, 104, 117, 130]
def split : Second.Split 11 := ⟨3,6,11,5,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300000000000100200300400000100200300400000000100200300400500000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 90, 95, 96, 97, 101, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 90, 95, 96, 97, 101, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 2885 (start 13) gridRef13x443 := runRef13x443

theorem grid : Lift.gate 142 13 13 frame split 32763
    (Carrier.stop 142 schedule gridRef13x443) = true := by decide +kernel

theorem entered : Lift.Entry rule 32763 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,29,37⟩ 141 13 32763
    (Carrier.stop 142 schedule gridRef13x443) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32763 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32763 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 84, 85, 90, 95, 96, 97, 101, 102, 103, 104]

theorem transferred : RawEntry witness split 32763 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32763 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32763 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32763) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32763+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32763) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32763 frame ∧
      Highway (fun i => orbit v (32763+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x443
