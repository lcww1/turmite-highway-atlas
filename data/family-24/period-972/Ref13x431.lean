import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x431 205 0xc00000100200300000000100200000100200300400500600000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100200000100000100200300000000100200000100200300400500600000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 6836
#last_grid gridRef13x431 runRef13x431

namespace Ref13x431
def rule := Lift.literal 204 [11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 89, 92, 93, 97, 99, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 187, 188, 195, 198, 199, 203]
def split : Second.Split 11 := ⟨3,5,11,5,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-24),.south⟩
def schedule := 0xc00000100200300000000100200000100200300400500600000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100200000100000100200300000000100200000100200300400500600000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 89, 92, 93, 97, 99, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 187, 188, 195, 198, 199, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 89, 92, 93, 97, 99, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 184, 187, 188, 195, 198, 199, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 6836 (start 25) gridRef13x431 := runRef13x431

theorem grid : Lift.gate 205 13 25 frame split 59833
    (Carrier.stop 205 schedule gridRef13x431) = true := by decide +kernel

theorem entered : Lift.Entry rule 59833 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-25,36,39⟩ 204 25 59833
    (Carrier.stop 205 schedule gridRef13x431) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59833 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59833 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 89, 92, 93, 97, 99, 102, 103, 105]

theorem transferred : RawEntry witness split 59833 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59833 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59833 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59833) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59833+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59833) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59833 frame ∧
      Highway (fun i => orbit v (59833+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x431
