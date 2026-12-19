import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x442 208 0xc00000000000100200300400500600700000000000000000000000100200000000100000100200000000100000100000100000000000000000000100000100000100000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000100000000000000100000100200300000100000000000100000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 5445
#last_grid gridRef13x442 runRef13x442

namespace Ref13x442
def rule := Lift.literal 207 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 87, 88, 89, 91, 95, 97, 98, 99, 100, 102, 117, 130, 143, 156, 163, 165, 167, 169, 170, 171, 172, 173, 174, 176, 178, 180, 181, 184, 186, 187, 190, 191, 192, 193, 194, 195, 196, 204, 205, 206]
def split : Second.Split 11 := ⟨3,6,10,5,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00000000000100200300400500600700000000000000000000000100200000000100000100200000000100000100000100000000000000000000100000100000100000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000100000000000000100000100200300000100000000000100000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 87, 88, 89, 91, 95, 97, 98, 99, 100, 102, 117, 130, 143, 156, 163, 165, 167, 169, 170, 171, 172, 173, 174, 176, 178, 180, 181, 184, 186, 187, 190, 191, 192, 193, 194, 195, 196, 204, 205, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 87, 88, 89, 91, 95, 97, 98, 99, 100, 102, 117, 130, 143, 156, 163, 165, 167, 169, 170, 171, 172, 173, 174, 176, 178, 180, 181, 184, 186, 187, 190, 191, 192, 193, 194, 195, 196, 204, 205, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 5445 (start 19) gridRef13x442 := runRef13x442

theorem grid : Lift.gate 208 23 19 frame split 46176
    (Carrier.stop 208 schedule gridRef13x442) = true := by decide +kernel

theorem entered : Lift.Entry rule 46176 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,37,37⟩ 207 19 46176
    (Carrier.stop 208 schedule gridRef13x442) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46176 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46176 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 87, 88, 89, 91, 95, 97, 98, 99, 100, 102, 117, 130, 143, 156, 163, 165, 167, 169, 170, 171, 172, 173, 174, 176, 178, 180, 181, 184, 186, 187, 190, 191, 192, 193, 194, 195, 196, 204, 205, 206]

theorem transferred : RawEntry witness split 46176 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46176 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46176 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46176) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46176+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46176) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46176 frame ∧
      Highway (fun i => orbit v (46176+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x442
