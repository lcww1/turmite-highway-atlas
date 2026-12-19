import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x518 216 0xc00000000000000000000100200300400000000000000100000000000100200000100200300000100000000000000000000100200300000000000100000000000100200300400500600000100000100200300000100200000100000000100000100200000100000100200000100200000100000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 6689
#last_grid gridRef13x518 runRef13x518

namespace Ref13x518
def rule := Lift.literal 215 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 141, 144, 147, 149, 152, 154, 155, 157, 160, 164, 166, 173, 174, 175, 177, 178, 179, 183, 184, 185, 186, 187, 188, 190, 194, 197, 198, 199, 201, 202, 203, 204, 209, 210, 211, 212, 213, 214]
def split : Second.Split 11 := ⟨4,3,2,4,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000000000000000000100200300400000000000000100000000000100200000100200300000100000000000000000000100200300000000000100000000000100200300400500600000100000100200300000100200000100000000100000100200000100000100200000100200000100000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 141, 144, 147, 149, 152, 154, 155, 157, 160, 164, 166, 173, 174, 175, 177, 178, 179, 183, 184, 185, 186, 187, 188, 190, 194, 197, 198, 199, 201, 202, 203, 204, 209, 210, 211, 212, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 141, 144, 147, 149, 152, 154, 155, 157, 160, 164, 166, 173, 174, 175, 177, 178, 179, 183, 184, 185, 186, 187, 188, 190, 194, 197, 198, 199, 201, 202, 203, 204, 209, 210, 211, 212, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6689 (start 11) gridRef13x518 := runRef13x518

theorem grid : Lift.gate 216 15 11 frame split 54959
    (Carrier.stop 216 schedule gridRef13x518) = true := by decide +kernel

theorem entered : Lift.Entry rule 54959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-22,36,39⟩ 215 11 54959
    (Carrier.stop 216 schedule gridRef13x518) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54959 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 141, 144, 147, 149, 152, 154, 155, 157, 160, 164, 166, 173, 174, 175, 177, 178, 179, 183, 184, 185, 186, 187, 188, 190, 194, 197, 198, 199, 201, 202, 203, 204, 209, 210, 211, 212, 213, 214]

theorem transferred : RawEntry witness split 54959 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54959 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54959+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54959) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54959 frame ∧
      Highway (fun i => orbit v (54959+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x518
