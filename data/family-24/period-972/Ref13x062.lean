import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x062 181 0xc00000000000000000000100000100000000100000100200000100200000000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 4909
#last_grid gridRef13x062 runRef13x062

namespace Ref13x062
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 154, 155, 156, 158, 159, 160, 161, 164, 167, 169, 170, 172, 174, 175, 176, 177, 178, 179]
def split : Second.Split 11 := ⟨0,5,2,8,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xc00000000000000000000100000100000000100000100200000100200000000000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 154, 155, 156, 158, 159, 160, 161, 164, 167, 169, 170, 172, 174, 175, 176, 177, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 154, 155, 156, 158, 159, 160, 161, 164, 167, 169, 170, 172, 174, 175, 176, 177, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4909 (start 17) gridRef13x062 := runRef13x062

theorem grid : Lift.gate 181 20 17 frame split 38103
    (Carrier.stop 181 schedule gridRef13x062) = true := by decide +kernel

theorem entered : Lift.Entry rule 38103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,31,32⟩ 180 17 38103
    (Carrier.stop 181 schedule gridRef13x062) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38103 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 154, 155, 156, 158, 159, 160, 161, 164, 167, 169, 170, 172, 174, 175, 176, 177, 178, 179]

theorem transferred : RawEntry witness split 38103 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38103 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38103+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38103) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38103 frame ∧
      Highway (fun i => orbit v (38103+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x062
