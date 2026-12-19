import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x118 176 0xc00d00e00000000000000100000000100200300000000000100000000000100000000100200300400000100200300000000000000000000100200300400000100200300400000000100000100200300400500600700800000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 3918
#last_grid gridRef13x118 runRef13x118

namespace Ref13x118
def rule := Lift.literal 175 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 126, 128, 129, 134, 139, 140, 141, 142, 143, 144, 148, 153, 154, 156, 157, 158, 160, 161, 162, 166, 167, 169, 170, 171, 172]
def split : Second.Split 11 := ⟨8,0,1,0,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00d00e00000000000000100000000100200300000000000100000000000100000000100200300400000100200300000000000000000000100200300400000100200300400000000100000100200300400500600700800000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 126, 128, 129, 134, 139, 140, 141, 142, 143, 144, 148, 153, 154, 156, 157, 158, 160, 161, 162, 166, 167, 169, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 126, 128, 129, 134, 139, 140, 141, 142, 143, 144, 148, 153, 154, 156, 157, 158, 160, 161, 162, 166, 167, 169, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 3918 (start 16) gridRef13x118 := runRef13x118

theorem grid : Lift.gate 176 18 16 frame split 36534
    (Carrier.stop 176 schedule gridRef13x118) = true := by decide +kernel

theorem entered : Lift.Entry rule 36534 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,35,30⟩ 175 16 36534
    (Carrier.stop 176 schedule gridRef13x118) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36534 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36534 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 126, 128, 129, 134, 139, 140, 141, 142, 143, 144, 148, 153, 154, 156, 157, 158, 160, 161, 162, 166, 167, 169, 170, 171, 172]

theorem transferred : RawEntry witness split 36534 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36534 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36534 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36534) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36534+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36534) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36534 frame ∧
      Highway (fun i => orbit v (36534+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x118
