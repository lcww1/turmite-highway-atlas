import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x600 205 0xf00000000000000100000100200300400500000000100000100000100000100000100000000100000100200000000000000100000100200000000000000000000100200300000100200300400500600700000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 5464
#last_grid gridRef16x600 runRef16x600

namespace Ref16x600
def rule := Lift.literal 204 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 158, 162, 163, 164, 165, 166, 167, 170, 172, 173, 174, 175, 178, 180, 181, 183, 185, 187, 189, 191, 192, 198, 200, 201, 202, 203]
def split : Second.Split 14 := ⟨3,1,0,8,11,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf00000000000000100000100200300400500000000100000100000100000100000100000000100000100200000000000000100000100200000000000000000000100200300000100200300400500600700000100200300000100000100000000000100000000000000000100000000100200300400500600000100200300000000000100200300000100200000100200300400500000000100200300400500600000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 158, 162, 163, 164, 165, 166, 167, 170, 172, 173, 174, 175, 178, 180, 181, 183, 185, 187, 189, 191, 192, 198, 200, 201, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 158, 162, 163, 164, 165, 166, 167, 170, 172, 173, 174, 175, 178, 180, 181, 183, 185, 187, 189, 191, 192, 198, 200, 201, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 5464 (start 19) gridRef16x600 := runRef16x600

theorem grid : Lift.gate 205 13 19 frame split 56909
    (Carrier.stop 205 schedule gridRef16x600) = true := by decide +kernel

theorem entered : Lift.Entry rule 56909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-23,38,39⟩ 204 19 56909
    (Carrier.stop 205 schedule gridRef16x600) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56909 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 104, 105, 111, 114, 118, 119, 120, 124, 131, 132, 134, 135, 136, 137, 138, 140, 141, 142, 144, 146, 150, 158, 162, 163, 164, 165, 166, 167, 170, 172, 173, 174, 175, 178, 180, 181, 183, 185, 187, 189, 191, 192, 198, 200, 201, 202, 203]

theorem transferred : RawEntry witness split 56909 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56909 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56909+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=56909) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56909 frame ∧
      Highway (fun i => orbit v (56909+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x600
