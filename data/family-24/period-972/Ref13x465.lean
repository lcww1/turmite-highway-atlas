import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x465 181 0xc00d00e00f00000000100200000100000100000100000100000100200300000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000000000000100000100200000000000100000000000100200000100000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 4852
#last_grid gridRef13x465 runRef13x465

namespace Ref13x465
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 75, 79, 81, 83, 86, 87, 88, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 117, 130, 143, 156, 159, 160, 164, 166, 168, 170, 172, 175, 176]
def split : Second.Split 11 := ⟨3,8,9,5,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,19),.north⟩
def schedule := 0xc00d00e00f00000000100200000100000100000100000100000100200300000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000000000000100000100200000000000100000000000100200000100000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 79, 81, 83, 86, 87, 88, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 117, 130, 143, 156, 159, 160, 164, 166, 168, 170, 172, 175, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 79, 81, 83, 86, 87, 88, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 117, 130, 143, 156, 159, 160, 164, 166, 168, 170, 172, 175, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4852 (start 15) gridRef13x465 := runRef13x465

theorem grid : Lift.gate 181 14 15 frame split 48767
    (Carrier.stop 181 schedule gridRef13x465) = true := by decide +kernel

theorem entered : Lift.Entry rule 48767 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,36,39⟩ 180 15 48767
    (Carrier.stop 181 schedule gridRef13x465) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48767 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48767 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [11, 24, 37, 50, 63, 75, 79, 81, 83, 86, 87, 88, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 117, 130, 143, 156, 159, 160, 164, 166, 168, 170, 172, 175, 176]

theorem transferred : RawEntry witness split 48767 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48767 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48767 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48767) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48767+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48767) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48767 frame ∧
      Highway (fun i => orbit v (48767+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x465
