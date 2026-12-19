import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x119 165 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100000000000000100000100200000000100200300400000000100000000100000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 5799
#last_grid gridRef13x119 runRef13x119

namespace Ref13x119
def rule := Lift.literal 164 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 91, 92, 95, 97, 98, 99, 100, 102, 105, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨0,9,11,8,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-21),.south⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100000000000000100000100200000000100200300400000000100000000100000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 91, 92, 95, 97, 98, 99, 100, 102, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=164) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 91, 92, 95, 97, 98, 99, 100, 102, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 5799 (start 19) gridRef13x119 := runRef13x119

theorem grid : Lift.gate 165 13 19 frame split 45955
    (Carrier.stop 165 schedule gridRef13x119) = true := by decide +kernel

theorem entered : Lift.Entry rule 45955 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,32,34⟩ 164 19 45955
    (Carrier.stop 165 schedule gridRef13x119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45955 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45955 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 91, 92, 95, 97, 98, 99, 100, 102, 105]

theorem transferred : RawEntry witness split 45955 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45955 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45955 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45955) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45955+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45955) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45955 frame ∧
      Highway (fun i => orbit v (45955+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x119
