import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x104 210 0xc00000000000000000000000000100200000100000100200300400000100000100000000000000100000000000000100000000000000100200000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 10857
#last_grid gridRef13x104 runRef13x104

namespace Ref13x104
def rule := Lift.literal 209 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 171, 174, 175, 176, 177, 179, 180, 181, 182, 184, 185, 186, 187, 189, 191, 196, 198, 201, 202, 203, 204, 205, 206, 207, 208]
def split : Second.Split 11 := ⟨0,8,8,8,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00000000000000000000000000100200000100000100200300400000100000100000000000000100000000000000100000000000000100200000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 171, 174, 175, 176, 177, 179, 180, 181, 182, 184, 185, 186, 187, 189, 191, 196, 198, 201, 202, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=209) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 171, 174, 175, 176, 177, 179, 180, 181, 182, 184, 185, 186, 187, 189, 191, 196, 198, 201, 202, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 10857 (start 29) gridRef13x104 := runRef13x104

theorem grid : Lift.gate 210 18 29 frame split 104084
    (Carrier.stop 210 schedule gridRef13x104) = true := by decide +kernel

theorem entered : Lift.Entry rule 104084 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-22,47,54⟩ 209 29 104084
    (Carrier.stop 210 schedule gridRef13x104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104084 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104084 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 171, 174, 175, 176, 177, 179, 180, 181, 182, 184, 185, 186, 187, 189, 191, 196, 198, 201, 202, 203, 204, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 104084 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104084 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104084 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104084) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104084+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104084) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104084 frame ∧
      Highway (fun i => orbit v (104084+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x104
