import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x194 215 0xc00d00e00000000100200300000000000000000100200000100200000000100000000100200300000000100000000000000100200000000100000000000100200300000000100000100000000100000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 7483
#last_grid gridRef13x194 runRef13x194

namespace Ref13x194
def rule := Lift.literal 214 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 155, 158, 161, 162, 164, 165, 167, 169, 170, 174, 175, 176, 178, 179, 182, 183, 184, 185, 187, 188, 192, 193, 195, 196, 199, 202, 203, 204, 205, 206, 210, 211]
def split : Second.Split 11 := ⟨1,6,2,7,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xc00d00e00000000100200300000000000000000100200000100200000000100000000100200300000000100000000000000100200000000100000000000100200300000000100000100000000100000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100000000000100200300000100000000100200000000100200300400500000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 155, 158, 161, 162, 164, 165, 167, 169, 170, 174, 175, 176, 178, 179, 182, 183, 184, 185, 187, 188, 192, 193, 195, 196, 199, 202, 203, 204, 205, 206, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=214) (rs:=[11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 155, 158, 161, 162, 164, 165, 167, 169, 170, 174, 175, 176, 178, 179, 182, 183, 184, 185, 187, 188, 192, 193, 195, 196, 199, 202, 203, 204, 205, 206, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 7483 (start 24) gridRef13x194 := runRef13x194

theorem grid : Lift.gate 215 15 24 frame split 70815
    (Carrier.stop 215 schedule gridRef13x194) = true := by decide +kernel

theorem entered : Lift.Entry rule 70815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,40,47⟩ 214 24 70815
    (Carrier.stop 215 schedule gridRef13x194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70815 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70815 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [11, 24, 37, 50, 63, 76, 77, 83, 84, 87, 88, 90, 94, 95, 96, 98, 101, 104, 105, 117, 130, 143, 155, 158, 161, 162, 164, 165, 167, 169, 170, 174, 175, 176, 178, 179, 182, 183, 184, 185, 187, 188, 192, 193, 195, 196, 199, 202, 203, 204, 205, 206, 210, 211]

theorem transferred : RawEntry witness split 70815 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70815 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70815 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=70815) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70815+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=70815) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70815 frame ∧
      Highway (fun i => orbit v (70815+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x194
