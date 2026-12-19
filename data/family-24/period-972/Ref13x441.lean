import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x441 186 0xc00000100200000000000000000000000000100200000000000100200000000100200300400000000100000000100200300400000100000100200300000000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 4053
#last_grid gridRef13x441 runRef13x441

namespace Ref13x441
def rule := Lift.literal 185 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 151, 156, 157, 159, 160, 165, 166, 169, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 184]
def split : Second.Split 11 := ⟨5,3,2,3,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100200000000000000000000000000100200000000000100200000000100200300400000000100000000100200300400000100000100200300000000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 151, 156, 157, 159, 160, 165, 166, 169, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 151, 156, 157, 159, 160, 165, 166, 169, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 4053 (start 12) gridRef13x441 := runRef13x441

theorem grid : Lift.gate 186 13 12 frame split 36831
    (Carrier.stop 186 schedule gridRef13x441) = true := by decide +kernel

theorem entered : Lift.Entry rule 36831 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,36,34⟩ 185 12 36831
    (Carrier.stop 186 schedule gridRef13x441) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36831 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36831 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 145, 149, 151, 156, 157, 159, 160, 165, 166, 169, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 184]

theorem transferred : RawEntry witness split 36831 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36831 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36831 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36831) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36831+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=36831) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36831 frame ∧
      Highway (fun i => orbit v (36831+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x441
