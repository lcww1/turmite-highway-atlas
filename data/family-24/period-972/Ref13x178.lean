import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x178 201 0xc00000100200000000000100200000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100000100200000100200000100200000000000100200000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 9811
#last_grid gridRef13x178 runRef13x178

namespace Ref13x178
def rule := Lift.literal 200 [11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 88, 89, 90, 93, 96, 99, 101, 104, 105, 117, 130, 143, 156, 169, 183, 186, 187, 189, 190, 191, 194, 195, 196, 199]
def split : Second.Split 11 := ⟨1,4,10,7,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,4),.north⟩
def schedule := 0xc00000100200000000000100200000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100000100200000100200000100200000000000100200000000000100000000100200000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 88, 89, 90, 93, 96, 99, 101, 104, 105, 117, 130, 143, 156, 169, 183, 186, 187, 189, 190, 191, 194, 195, 196, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=200) (rs:=[11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 88, 89, 90, 93, 96, 99, 101, 104, 105, 117, 130, 143, 156, 169, 183, 186, 187, 189, 190, 191, 194, 195, 196, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 9811 (start 27) gridRef13x178 := runRef13x178

theorem grid : Lift.gate 201 35 27 frame split 92841
    (Carrier.stop 201 schedule gridRef13x178) = true := by decide +kernel

theorem entered : Lift.Entry rule 92841 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-27,48,55⟩ 200 27 92841
    (Carrier.stop 201 schedule gridRef13x178) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92841 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92841 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 80, 81, 83, 84, 85, 88, 89, 90, 93, 96, 99, 101, 104, 105]

theorem transferred : RawEntry witness split 92841 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92841 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92841 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92841) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92841+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92841) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92841 frame ∧
      Highway (fun i => orbit v (92841+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x178
