import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x226 143 0xc00000000100000100000100000000100000000000100000100200000000100200300400500000000100000100200300400500600700800900a00000100200000100200300000000000000000000100200300400500600000000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 5598
#last_grid gridRef13x226 runRef13x226

namespace Ref13x226
def rule := Lift.literal 142 [11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 84, 91, 92, 93, 94, 95, 96, 100, 103, 114, 116, 117, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 141]
def split : Second.Split 11 := ⟨1,8,10,7,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,19),.north⟩
def schedule := 0xc00000000100000100000100000000100000000000100000100200000000100200300400500000000100000100200300400500600700800900a00000100200000100200300000000000000000000100200300400500600000000000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 84, 91, 92, 93, 94, 95, 96, 100, 103, 114, 116, 117, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=142) (rs:=[11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 84, 91, 92, 93, 94, 95, 96, 100, 103, 114, 116, 117, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 5598 (start 20) gridRef13x226 := runRef13x226

theorem grid : Lift.gate 143 14 20 frame split 59227
    (Carrier.stop 143 schedule gridRef13x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 59227 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,40,41⟩ 142 20 59227
    (Carrier.stop 143 schedule gridRef13x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59227 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59227 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [11, 24, 37, 50, 63, 76, 77, 80, 82, 83, 84, 91, 92, 93, 94, 95, 96, 100, 103, 114, 116, 117, 123, 124, 127, 129, 130, 131, 133, 134, 136, 138, 140, 141]

theorem transferred : RawEntry witness split 59227 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59227 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59227 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59227) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59227+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59227) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59227 frame ∧
      Highway (fun i => orbit v (59227+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x226
