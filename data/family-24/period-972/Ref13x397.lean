import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x397 184 0xc00000100000000000000000100200000100000100200000100200000000100000000000100000000100200300000000100200300000000000000000100200300400500000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 4850
#last_grid gridRef13x397 runRef13x397

namespace Ref13x397
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 157, 158, 160, 161, 162, 164, 165, 168, 171, 173, 176, 177, 178, 179, 180, 182]
def split : Second.Split 11 := ⟨3,3,1,5,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00000100000000000000000100200000100000100200000100200000000100000000000100000000100200300000000100200300000000000000000100200300400500000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 157, 158, 160, 161, 162, 164, 165, 168, 171, 173, 176, 177, 178, 179, 180, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 157, 158, 160, 161, 162, 164, 165, 168, 171, 173, 176, 177, 178, 179, 180, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 4850 (start 17) gridRef13x397 := runRef13x397

theorem grid : Lift.gate 184 27 17 frame split 51046
    (Carrier.stop 184 schedule gridRef13x397) = true := by decide +kernel

theorem entered : Lift.Entry rule 51046 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-24,36,43⟩ 183 17 51046
    (Carrier.stop 184 schedule gridRef13x397) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51046 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51046 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 134, 137, 138, 144, 145, 146, 147, 148, 152, 153, 157, 158, 160, 161, 162, 164, 165, 168, 171, 173, 176, 177, 178, 179, 180, 182]

theorem transferred : RawEntry witness split 51046 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51046 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51046 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51046) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51046+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51046) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51046 frame ∧
      Highway (fun i => orbit v (51046+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x397
