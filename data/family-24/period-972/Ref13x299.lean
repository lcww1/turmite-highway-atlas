import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x299 192 0xc00d00e00f00000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000000000000100000100000100200000000000100200300000000100200300000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 7364
#last_grid gridRef13x299 runRef13x299

namespace Ref13x299
def rule := Lift.literal 191 [11, 24, 37, 50, 63, 75, 80, 81, 85, 86, 90, 91, 92, 95, 97, 99, 100, 101, 102, 103, 117, 130, 143, 156, 169, 181, 186, 187]
def split : Second.Split 11 := ⟨2,4,11,6,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,5),.east⟩
def schedule := 0xc00d00e00f00000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000000000000100000100000100200000000000100200300000000100200300000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[11, 24, 37, 50, 63, 75, 80, 81, 85, 86, 90, 91, 92, 95, 97, 99, 100, 101, 102, 103, 117, 130, 143, 156, 169, 181, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=191) (rs:=[11, 24, 37, 50, 63, 75, 80, 81, 85, 86, 90, 91, 92, 95, 97, 99, 100, 101, 102, 103, 117, 130, 143, 156, 169, 181, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 7364 (start 23) gridRef13x299 := runRef13x299

theorem grid : Lift.gate 192 36 23 frame split 66634
    (Carrier.stop 192 schedule gridRef13x299) = true := by decide +kernel

theorem entered : Lift.Entry rule 66634 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-19,40,41⟩ 191 23 66634
    (Carrier.stop 192 schedule gridRef13x299) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66634 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66634 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 80, 81, 85, 86, 90, 91, 92, 95, 97, 99, 100, 101, 102, 103]

theorem transferred : RawEntry witness split 66634 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66634 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66634 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66634) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66634+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66634) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66634 frame ∧
      Highway (fun i => orbit v (66634+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x299
