import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x193 218 0xc00000100000100000000000100000100200000100000100000100200300400500600700800000000000100200300000100200000100200000100200300000000100200000100200300000000100000000100000100200300000100200300400000000100200300000000000000000100200300400500000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 4514
#last_grid gridRef13x193 runRef13x193

namespace Ref13x193
def rule := Lift.literal 217 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 158, 162, 164, 165, 167, 168, 172, 175, 176, 180, 183, 186, 190, 191, 192, 201, 203, 205, 208, 210, 211, 212, 214, 216]
def split : Second.Split 11 := ⟨1,6,1,7,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00000100000100000000000100000100200000100000100000100200300400500600700800000000000100200300000100200000100200000100200300000000100200000100200300000000100000000100000100200300000100200300400000000100200300000000000000000100200300400500000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 158, 162, 164, 165, 167, 168, 172, 175, 176, 180, 183, 186, 190, 191, 192, 201, 203, 205, 208, 210, 211, 212, 214, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=217) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 158, 162, 164, 165, 167, 168, 172, 175, 176, 180, 183, 186, 190, 191, 192, 201, 203, 205, 208, 210, 211, 212, 214, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 4514 (start 16) gridRef13x193 := runRef13x193

theorem grid : Lift.gate 218 20 16 frame split 46930
    (Carrier.stop 218 schedule gridRef13x193) = true := by decide +kernel

theorem entered : Lift.Entry rule 46930 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-17,35,38⟩ 217 16 46930
    (Carrier.stop 218 schedule gridRef13x193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46930 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46930 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 158, 162, 164, 165, 167, 168, 172, 175, 176, 180, 183, 186, 190, 191, 192, 201, 203, 205, 208, 210, 211, 212, 214, 216]

theorem transferred : RawEntry witness split 46930 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46930 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46930 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46930) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46930+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46930) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46930 frame ∧
      Highway (fun i => orbit v (46930+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x193
