import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x271 177 0xf01000000000000100000000000100200000100000100200000000100200300400500000000000100200300000000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 5432
#last_grid gridRef16x271 runRef16x271

namespace Ref16x271
def rule := Lift.literal 176 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 147, 151, 152, 153, 159, 160, 163, 165, 168, 169, 170, 172, 173, 174]
def split : Second.Split 14 := ⟨10,7,13,1,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0xf01000000000000100000000000100200000100000100200000000100200300400500000000000100200300000000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 147, 151, 152, 153, 159, 160, 163, 165, 168, 169, 170, 172, 173, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=176) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 147, 151, 152, 153, 159, 160, 163, 165, 168, 169, 170, 172, 173, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 5432 (start 25) gridRef16x271 := runRef16x271

theorem grid : Lift.gate 177 13 25 frame split 50333
    (Carrier.stop 177 schedule gridRef16x271) = true := by decide +kernel

theorem entered : Lift.Entry rule 50333 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-11,38,34⟩ 176 25 50333
    (Carrier.stop 177 schedule gridRef16x271) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50333 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50333 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 147, 151, 152, 153, 159, 160, 163, 165, 168, 169, 170, 172, 173, 174]

theorem transferred : RawEntry witness split 50333 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50333 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50333 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50333) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50333+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=50333) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50333 frame ∧
      Highway (fun i => orbit v (50333+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x271
