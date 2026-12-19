import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x501 198 0xc00000100200000000000100000100200300400000100200000000000100000000000100000000100200300400500600700000100200300400500000000100000000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 5742
#last_grid gridRef13x501 runRef13x501

namespace Ref13x501
def rule := Lift.literal 197 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 157, 158, 164, 172, 173, 175, 176, 177, 179, 180, 181, 184, 189, 191, 192, 193, 196]
def split : Second.Split 11 := ⟨4,1,9,4,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00000100200000000000100000100200300400000100200000000000100000000000100000000100200300400500600700000100200300400500000000100000000000100200000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 157, 158, 164, 172, 173, 175, 176, 177, 179, 180, 181, 184, 189, 191, 192, 193, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=197) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 157, 158, 164, 172, 173, 175, 176, 177, 179, 180, 181, 184, 189, 191, 192, 193, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 5742 (start 11) gridRef13x501 := runRef13x501

theorem grid : Lift.gate 198 13 11 frame split 44245
    (Carrier.stop 198 schedule gridRef13x501) = true := by decide +kernel

theorem entered : Lift.Entry rule 44245 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,31,35⟩ 197 11 44245
    (Carrier.stop 198 schedule gridRef13x501) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44245 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44245 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 153, 154, 155, 157, 158, 164, 172, 173, 175, 176, 177, 179, 180, 181, 184, 189, 191, 192, 193, 196]

theorem transferred : RawEntry witness split 44245 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44245 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44245 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=44245) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44245+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=44245) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44245 frame ∧
      Highway (fun i => orbit v (44245+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x501
