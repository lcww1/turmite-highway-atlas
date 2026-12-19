import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x530 194 0xc00000000000100200000000000000100200000000100200300000100000000000000100000100200300400000000100200300000100000000000100000000000000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 4629
#last_grid gridRef13x530 runRef13x530

namespace Ref13x530
def rule := Lift.literal 193 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 163, 164, 169, 171, 172, 173, 174, 176, 180, 181, 184, 185, 186, 187, 190, 191, 192]
def split : Second.Split 11 := ⟨4,4,2,4,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000000000100200000000000000100200000000100200300000100000000000000100000100200300400000000100200300000100000000000100000000000000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 163, 164, 169, 171, 172, 173, 174, 176, 180, 181, 184, 185, 186, 187, 190, 191, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=193) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 163, 164, 169, 171, 172, 173, 174, 176, 180, 181, 184, 185, 186, 187, 190, 191, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 4629 (start 12) gridRef13x530 := runRef13x530

theorem grid : Lift.gate 194 13 12 frame split 38471
    (Carrier.stop 194 schedule gridRef13x530) = true := by decide +kernel

theorem entered : Lift.Entry rule 38471 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,32,34⟩ 193 12 38471
    (Carrier.stop 194 schedule gridRef13x530) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38471 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38471 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 163, 164, 169, 171, 172, 173, 174, 176, 180, 181, 184, 185, 186, 187, 190, 191, 192]

theorem transferred : RawEntry witness split 38471 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38471 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38471 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38471) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38471+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38471) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38471 frame ∧
      Highway (fun i => orbit v (38471+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x530
