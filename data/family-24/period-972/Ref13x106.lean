import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x106 178 0xc00000100000100000000000100000000000000100000100000000100000000000100000100200300000100000000100000000100000100200300400500600700800000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2819
#last_grid gridRef13x106 runRef13x106

namespace Ref13x106
def rule := Lift.literal 177 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 129, 131, 132, 133, 142, 144, 145, 147, 148, 150, 154, 156, 157, 158, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 174, 176]
def split : Second.Split 11 := ⟨0,8,10,8,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00000100000100000000000100000000000000100000100000000100000000000100000100200300000100000000100000000100000100200300400500600700800000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 129, 131, 132, 133, 142, 144, 145, 147, 148, 150, 154, 156, 157, 158, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 174, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=177) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 129, 131, 132, 133, 142, 144, 145, 147, 148, 150, 154, 156, 157, 158, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 174, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 2819 (start 12) gridRef13x106 := runRef13x106

theorem grid : Lift.gate 178 17 12 frame split 27656
    (Carrier.stop 178 schedule gridRef13x106) = true := by decide +kernel

theorem entered : Lift.Entry rule 27656 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,32,27⟩ 177 12 27656
    (Carrier.stop 178 schedule gridRef13x106) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27656 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27656 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 129, 131, 132, 133, 142, 144, 145, 147, 148, 150, 154, 156, 157, 158, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 174, 176]

theorem transferred : RawEntry witness split 27656 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27656 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27656 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27656) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27656+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27656) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27656 frame ∧
      Highway (fun i => orbit v (27656+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x106
