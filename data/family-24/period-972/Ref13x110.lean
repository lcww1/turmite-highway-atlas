import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x110 145 0xc00d00e00000000000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1961
#last_grid gridRef13x110 runRef13x110

namespace Ref13x110
def rule := Lift.literal 144 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 131, 138, 139, 140, 141]
def split : Second.Split 11 := ⟨0,9,2,8,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00000000000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 131, 138, 139, 140, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=144) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 131, 138, 139, 140, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 1961 (start 11) gridRef13x110 := runRef13x110

theorem grid : Lift.gate 145 13 11 frame split 21843
    (Carrier.stop 145 schedule gridRef13x110) = true := by decide +kernel

theorem entered : Lift.Entry rule 21843 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,26,32⟩ 144 11 21843
    (Carrier.stop 145 schedule gridRef13x110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21843 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21843 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 131, 138, 139, 140, 141]

theorem transferred : RawEntry witness split 21843 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21843 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21843 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21843) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21843+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21843) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21843 frame ∧
      Highway (fun i => orbit v (21843+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x110
