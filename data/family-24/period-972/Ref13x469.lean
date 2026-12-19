import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x469 158 0xc00d00e00000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200300400500600700800900000100000000000000100200000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 4726
#last_grid gridRef13x469 runRef13x469

namespace Ref13x469
def rule := Lift.literal 157 [11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 153, 154]
def split : Second.Split 11 := ⟨3,9,1,5,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-19),.east⟩
def schedule := 0xc00d00e00000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200300400500600700800900000100000000000000100200000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=157) (rs:=[11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 4726 (start 20) gridRef13x469 := runRef13x469

theorem grid : Lift.gate 158 15 20 frame split 48390
    (Carrier.stop 158 schedule gridRef13x469) = true := by decide +kernel

theorem entered : Lift.Entry rule 48390 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,39,38⟩ 157 20 48390
    (Carrier.stop 158 schedule gridRef13x469) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48390 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48390 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 153, 154]

theorem transferred : RawEntry witness split 48390 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48390 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48390 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48390) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48390+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48390) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48390 frame ∧
      Highway (fun i => orbit v (48390+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x469
