import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x215 138 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000000100000000000100000100200300000100000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2285
#last_grid gridRef13x215 runRef13x215

namespace Ref13x215
def rule := Lift.literal 137 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 85, 89, 91, 92, 93, 95, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]
def split : Second.Split 11 := ⟨7,2,0,1,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000000100000000000100000100200300000100000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 85, 89, 91, 92, 93, 95, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=137) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 85, 89, 91, 92, 93, 95, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 2285 (start 17) gridRef13x215 := runRef13x215

theorem grid : Lift.gate 138 13 17 frame split 20883
    (Carrier.stop 138 schedule gridRef13x215) = true := by decide +kernel

theorem entered : Lift.Entry rule 20883 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-12,27,26⟩ 137 17 20883
    (Carrier.stop 138 schedule gridRef13x215) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20883 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20883 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 85, 89, 91, 92, 93, 95, 96, 97, 98, 99, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 20883 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20883 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20883 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20883) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20883+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20883) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20883 frame ∧
      Highway (fun i => orbit v (20883+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x215
