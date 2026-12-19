import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x004 191 0xc00000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 8862
#last_grid gridRef13x004 runRef13x004

namespace Ref13x004
def rule := Lift.literal 190 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 184, 185, 186, 189]
def split : Second.Split 11 := ⟨0,0,4,8,9,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-26),.south⟩
def schedule := 0xc00000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 184, 185, 186, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 184, 185, 186, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 8862 (start 22) gridRef13x004 := runRef13x004

theorem grid : Lift.gate 191 15 22 frame split 75345
    (Carrier.stop 191 schedule gridRef13x004) = true := by decide +kernel

theorem entered : Lift.Entry rule 75345 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-29,48,52⟩ 190 22 75345
    (Carrier.stop 191 schedule gridRef13x004) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75345 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75345 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105]

theorem transferred : RawEntry witness split 75345 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75345 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75345 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75345) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75345+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75345) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75345 frame ∧
      Highway (fun i => orbit v (75345+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x004
