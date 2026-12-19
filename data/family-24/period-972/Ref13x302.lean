import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x302 213 0xc00000100200300400500000100000100200300000100200000000100200300000000000100200300400500600700800900a00b00c00000100000100200300400500600700800900a00000000100200000100000000000100000000000000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 9406
#last_grid gridRef13x302 runRef13x302

namespace Ref13x302
def rule := Lift.literal 212 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 163, 174, 176, 189, 190, 191, 195, 196, 199, 203, 205, 211]
def split : Second.Split 11 := ⟨6,4,9,2,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00000100200300400500000100000100200300000100200000000100200300000000000100200300400500600700800900a00b00c00000100000100200300400500600700800900a00000000100200000100000000000100000000000000000100200300400000000100200300000100000100200000000000100200300000000000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 163, 174, 176, 189, 190, 191, 195, 196, 199, 203, 205, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=212) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 163, 174, 176, 189, 190, 191, 195, 196, 199, 203, 205, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 9406 (start 14) gridRef13x302 := runRef13x302

theorem grid : Lift.gate 213 14 14 frame split 73665
    (Carrier.stop 213 schedule gridRef13x302) = true := by decide +kernel

theorem entered : Lift.Entry rule 73665 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-22,39,42⟩ 212 14 73665
    (Carrier.stop 213 schedule gridRef13x302) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73665 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73665 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 127, 128, 132, 133, 134, 137, 139, 143, 144, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 163, 174, 176, 189, 190, 191, 195, 196, 199, 203, 205, 211]

theorem transferred : RawEntry witness split 73665 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73665 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73665 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73665) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73665+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73665) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73665 frame ∧
      Highway (fun i => orbit v (73665+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x302
