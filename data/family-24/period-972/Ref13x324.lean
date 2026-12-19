import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x324 220 0xc00d00e00f01001101201301400000000000000100200300400500000000000100200000000000100200300000000100200000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300400500000000000100200000000000100200300000000100200000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 8736
#last_grid gridRef13x324 runRef13x324

namespace Ref13x324
def rule := Lift.literal 219 [11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 83, 84, 88, 89, 90, 93, 94, 95, 101, 102, 103, 104, 117, 130, 143, 156, 169, 182, 183, 184, 185, 186, 189, 190, 194, 195, 196, 199, 200, 201, 207, 208, 209, 210]
def split : Second.Split 11 := ⟨2,7,0,6,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-18),.south⟩
def schedule := 0xc00d00e00f01001101201301400000000000000100200300400500000000000100200000000000100200300000000100200000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300400500000000000100200000000000100200300000000100200000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 83, 84, 88, 89, 90, 93, 94, 95, 101, 102, 103, 104, 117, 130, 143, 156, 169, 182, 183, 184, 185, 186, 189, 190, 194, 195, 196, 199, 200, 201, 207, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=219) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 83, 84, 88, 89, 90, 93, 94, 95, 101, 102, 103, 104, 117, 130, 143, 156, 169, 182, 183, 184, 185, 186, 189, 190, 194, 195, 196, 199, 200, 201, 207, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 8736 (start 27) gridRef13x324 := runRef13x324

theorem grid : Lift.gate 220 13 27 frame split 78489
    (Carrier.stop 220 schedule gridRef13x324) = true := by decide +kernel

theorem entered : Lift.Entry rule 78489 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-19,51,43⟩ 219 27 78489
    (Carrier.stop 220 schedule gridRef13x324) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78489 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78489 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 78, 79, 80, 83, 84, 88, 89, 90, 93, 94, 95, 101, 102, 103, 104]

theorem transferred : RawEntry witness split 78489 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78489 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78489 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78489) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78489+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78489) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78489 frame ∧
      Highway (fun i => orbit v (78489+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x324
