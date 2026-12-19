import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x382 231 0xc00000100000000000000000100200300400000000000100000100000100000100200000100000100000100200300400500000000000000000000100200000100200000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100000100200000000100200000000000000100000100200000100000100200300000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 6482
#last_grid gridRef13x382 runRef13x382

namespace Ref13x382
def rule := Lift.literal 230 [11, 24, 37, 50, 63, 75, 77, 79, 83, 85, 88, 90, 91, 92, 93, 96, 97, 100, 102, 105, 117, 130, 143, 156, 169, 181, 183, 185, 186, 189, 192, 193, 194, 195, 196, 197, 203, 205, 207, 210, 212, 214, 216, 217, 218, 223, 224, 225, 226, 227, 229]
def split : Second.Split 11 := ⟨3,1,10,5,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,2),.south⟩
def schedule := 0xc00000100000000000000000100200300400000000000100000100000100000100200000100000100000100200300400500000000000000000000100200000100200000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000100000100200000000100200000000000000100000100200000100000100200300000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 83, 85, 88, 90, 91, 92, 93, 96, 97, 100, 102, 105, 117, 130, 143, 156, 169, 181, 183, 185, 186, 189, 192, 193, 194, 195, 196, 197, 203, 205, 207, 210, 212, 214, 216, 217, 218, 223, 224, 225, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 83, 85, 88, 90, 91, 92, 93, 96, 97, 100, 102, 105, 117, 130, 143, 156, 169, 181, 183, 185, 186, 189, 192, 193, 194, 195, 196, 197, 203, 205, 207, 210, 212, 214, 216, 217, 218, 223, 224, 225, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 6482 (start 26) gridRef13x382 := runRef13x382

theorem grid : Lift.gate 231 28 26 frame split 57489
    (Carrier.stop 231 schedule gridRef13x382) = true := by decide +kernel

theorem entered : Lift.Entry rule 57489 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-14,41,38⟩ 230 26 57489
    (Carrier.stop 231 schedule gridRef13x382) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57489 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57489 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 77, 79, 83, 85, 88, 90, 91, 92, 93, 96, 97, 100, 102, 105, 117, 130, 143, 156, 169, 181, 183, 185, 186, 189, 192, 193, 194, 195, 196, 197, 203, 205, 207, 210, 212, 214, 216, 217, 218, 223, 224, 225, 226, 227, 229]

theorem transferred : RawEntry witness split 57489 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57489 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57489 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57489) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57489+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57489) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57489 frame ∧
      Highway (fun i => orbit v (57489+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x382
