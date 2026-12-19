import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x480 162 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100200300000100000000100200000100000100000000000100200000100200000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 3855
#last_grid gridRef13x480 runRef13x480

namespace Ref13x480
def rule := Lift.literal 161 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 83, 86, 87, 88, 90, 92, 95, 96, 98, 102, 105, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨4,9,11,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,18),.north⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100200300000100000000100200000100000100000000000100200000100200000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 83, 86, 87, 88, 90, 92, 95, 96, 98, 102, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=161) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 83, 86, 87, 88, 90, 92, 95, 96, 98, 102, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 3855 (start 16) gridRef13x480 := runRef13x480

theorem grid : Lift.gate 162 13 16 frame split 34993
    (Carrier.stop 162 schedule gridRef13x480) = true := by decide +kernel

theorem entered : Lift.Entry rule 34993 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-17,31,37⟩ 161 16 34993
    (Carrier.stop 162 schedule gridRef13x480) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34993 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34993 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 83, 86, 87, 88, 90, 92, 95, 96, 98, 102, 105]

theorem transferred : RawEntry witness split 34993 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34993 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34993 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34993) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34993+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34993) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34993 frame ∧
      Highway (fun i => orbit v (34993+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x480
