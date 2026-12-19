import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x407 132 0xc00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100200300000000000000000100200300400500600000000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1685
#last_grid gridRef13x407 runRef13x407

namespace Ref13x407
def rule := Lift.literal 131 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 86, 93, 94, 95, 96, 97, 101, 102, 103, 105, 117, 130]
def split : Second.Split 11 := ⟨3,3,11,5,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100200300000000000000000100200300400500600000000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 86, 93, 94, 95, 96, 97, 101, 102, 103, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=131) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 86, 93, 94, 95, 96, 97, 101, 102, 103, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 1685 (start 11) gridRef13x407 := runRef13x407

theorem grid : Lift.gate 132 13 11 frame split 20575
    (Carrier.stop 132 schedule gridRef13x407) = true := by decide +kernel

theorem entered : Lift.Entry rule 20575 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,28,27⟩ 131 11 20575
    (Carrier.stop 132 schedule gridRef13x407) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20575 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20575 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 86, 93, 94, 95, 96, 97, 101, 102, 103, 105]

theorem transferred : RawEntry witness split 20575 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20575 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20575 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20575) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20575+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20575) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20575 frame ∧
      Highway (fun i => orbit v (20575+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x407
