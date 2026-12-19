import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x310 142 0xc00000000100000000000000000000100200300000100000000000000100200300400000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 1763
#last_grid gridRef13x310 runRef13x310

namespace Ref13x310
def rule := Lift.literal 141 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 118, 123, 124, 125, 126, 128, 132, 133, 134, 135, 136, 137, 139, 140]
def split : Second.Split 11 := ⟨2,5,10,6,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000100000000000000000000100200300000100000000000000100200300400000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 118, 123, 124, 125, 126, 128, 132, 133, 134, 135, 136, 137, 139, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=141) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 118, 123, 124, 125, 126, 128, 132, 133, 134, 135, 136, 137, 139, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 1763 (start 14) gridRef13x310 := runRef13x310

theorem grid : Lift.gate 142 19 14 frame split 20588
    (Carrier.stop 142 schedule gridRef13x310) = true := by decide +kernel

theorem entered : Lift.Entry rule 20588 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,30,27⟩ 141 14 20588
    (Carrier.stop 142 schedule gridRef13x310) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20588 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20588 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 118, 123, 124, 125, 126, 128, 132, 133, 134, 135, 136, 137, 139, 140]

theorem transferred : RawEntry witness split 20588 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20588 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20588 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20588) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20588+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20588) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20588 frame ∧
      Highway (fun i => orbit v (20588+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x310
