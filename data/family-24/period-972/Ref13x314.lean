import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x314 187 0xc00d00000000100200000000100200300000100200000000100200300000100000000000000100000000100000100200300400500000100200000100000100000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 4417
#last_grid gridRef13x314 runRef13x314

namespace Ref13x314
def rule := Lift.literal 186 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 146, 148, 151, 157, 159, 160, 162, 163, 164, 165, 167, 171, 172, 175, 179, 180, 183, 184]
def split : Second.Split 11 := ⟨2,6,2,6,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00000000100200000000100200300000100200000000100200300000100000000000000100000000100000100200300400500000100200000100000100000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 146, 148, 151, 157, 159, 160, 162, 163, 164, 165, 167, 171, 172, 175, 179, 180, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=186) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 146, 148, 151, 157, 159, 160, 162, 163, 164, 165, 167, 171, 172, 175, 179, 180, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 4417 (start 12) gridRef13x314 := runRef13x314

theorem grid : Lift.gate 187 13 12 frame split 39323
    (Carrier.stop 187 schedule gridRef13x314) = true := by decide +kernel

theorem entered : Lift.Entry rule 39323 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,33,34⟩ 186 12 39323
    (Carrier.stop 187 schedule gridRef13x314) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39323 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39323 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 146, 148, 151, 157, 159, 160, 162, 163, 164, 165, 167, 171, 172, 175, 179, 180, 183, 184]

theorem transferred : RawEntry witness split 39323 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39323 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39323 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=39323) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39323+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=39323) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39323 frame ∧
      Highway (fun i => orbit v (39323+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x314
