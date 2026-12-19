import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x526 227 0xc00d00000000000100200000000000000000100000100000000000000000000000000100000000000000000000000100200300000000000100000100000100000000000100200000100200000000000100000100200000000000100000000100200000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 5607
#last_grid gridRef13x526 runRef13x526

namespace Ref13x526
def rule := Lift.literal 226 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 157, 158, 161, 164, 165, 167, 168, 169, 172, 174, 175, 176, 179, 182, 183, 184, 186, 188, 190, 191, 192, 196, 197, 198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210, 211, 213, 215, 216, 217, 218, 219, 222, 223, 224]
def split : Second.Split 11 := ⟨4,6,1,4,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xc00d00000000000100200000000000000000100000100000000000000000000000000100000000000000000000000100200300000000000100000100000100000000000100200000100200000000000100000100200000000000100000000100200000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 157, 158, 161, 164, 165, 167, 168, 169, 172, 174, 175, 176, 179, 182, 183, 184, 186, 188, 190, 191, 192, 196, 197, 198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210, 211, 213, 215, 216, 217, 218, 219, 222, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=226) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 157, 158, 161, 164, 165, 167, 168, 169, 172, 174, 175, 176, 179, 182, 183, 184, 186, 188, 190, 191, 192, 196, 197, 198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210, 211, 213, 215, 216, 217, 218, 219, 222, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 5607 (start 22) gridRef13x526 := runRef13x526

theorem grid : Lift.gate 227 21 22 frame split 50400
    (Carrier.stop 227 schedule gridRef13x526) = true := by decide +kernel

theorem entered : Lift.Entry rule 50400 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,46,33⟩ 226 22 50400
    (Carrier.stop 227 schedule gridRef13x526) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50400 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50400 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 157, 158, 161, 164, 165, 167, 168, 169, 172, 174, 175, 176, 179, 182, 183, 184, 186, 188, 190, 191, 192, 196, 197, 198, 199, 200, 201, 202, 204, 205, 206, 207, 208, 209, 210, 211, 213, 215, 216, 217, 218, 219, 222, 223, 224]

theorem transferred : RawEntry witness split 50400 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50400 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50400 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50400) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50400+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50400) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50400 frame ∧
      Highway (fun i => orbit v (50400+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x526
