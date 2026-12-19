import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x191 157 0xc00000000000100000100200000100200300400500000100000100000100200300400500000100000000000100200300000000100200300400500600700800000100200300000000000000000100000000100200000000000000000100000100200300400000100000000100200000100000000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 5368
#last_grid gridRef13x191 runRef13x191

namespace Ref13x191
def rule := Lift.literal 156 [11, 24, 37, 50, 63, 76, 78, 80, 81, 83, 86, 87, 89, 94, 96, 97, 98, 99, 100, 103, 104, 106, 107, 108, 109, 110, 114, 123, 124, 128, 129, 130, 132, 138, 140, 142, 148, 151, 153, 154, 155]
def split : Second.Split 11 := ⟨1,5,11,7,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,17),.north⟩
def schedule := 0xc00000000000100000100200000100200300400500000100000100000100200300400500000100000000000100200300000000100200300400500600700800000100200300000000000000000100000000100200000000000000000100000100200300400000100000000100200000100000000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[11, 24, 37, 50, 63, 76, 78, 80, 81, 83, 86, 87, 89, 94, 96, 97, 98, 99, 100, 103, 104, 106, 107, 108, 109, 110, 114, 123, 124, 128, 129, 130, 132, 138, 140, 142, 148, 151, 153, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=156) (rs:=[11, 24, 37, 50, 63, 76, 78, 80, 81, 83, 86, 87, 89, 94, 96, 97, 98, 99, 100, 103, 104, 106, 107, 108, 109, 110, 114, 123, 124, 128, 129, 130, 132, 138, 140, 142, 148, 151, 153, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 5368 (start 27) gridRef13x191 := runRef13x191

theorem grid : Lift.gate 157 22 27 frame split 43903
    (Carrier.stop 157 schedule gridRef13x191) = true := by decide +kernel

theorem entered : Lift.Entry rule 43903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-10,38,38⟩ 156 27 43903
    (Carrier.stop 157 schedule gridRef13x191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43903 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [11, 24, 37, 50, 63, 76, 78, 80, 81, 83, 86, 87, 89, 94, 96, 97, 98, 99, 100, 103, 104, 106, 107, 108, 109, 110, 114, 123, 124, 128, 129, 130, 132, 138, 140, 142, 148, 151, 153, 154, 155]

theorem transferred : RawEntry witness split 43903 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43903 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43903+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43903) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43903 frame ∧
      Highway (fun i => orbit v (43903+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x191
