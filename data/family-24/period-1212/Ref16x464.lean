import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x464 176 0xf01001101200000000100200300400000000100000000000000000000100000000000000100000100200300000000000100000100000100200300400000000100200000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 2185
#last_grid gridRef16x464 runRef16x464

namespace Ref16x464
def rule := Lift.literal 175 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 134, 135, 140, 142, 144, 145, 146, 150, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 170, 171]
def split : Second.Split 14 := ⟨2,4,14,9,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01001101200000000100200300400000000100000000000000000000100000000000000100000100200300000000000100000100000100200300400000000100200000100200300400500600000100200000100200000100000100000000000000100200300400500600700800000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 134, 135, 140, 142, 144, 145, 146, 150, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=175) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 134, 135, 140, 142, 144, 145, 146, 150, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 2185 (start 12) gridRef16x464 := runRef16x464

theorem grid : Lift.gate 176 13 12 frame split 28535
    (Carrier.stop 176 schedule gridRef16x464) = true := by decide +kernel

theorem entered : Lift.Entry rule 28535 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,32⟩ 175 12 28535
    (Carrier.stop 176 schedule gridRef16x464) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28535 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28535 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 111, 112, 113, 114, 116, 118, 121, 124, 131, 134, 135, 140, 142, 144, 145, 146, 150, 152, 153, 154, 155, 157, 158, 159, 160, 161, 162, 164, 165, 170, 171]

theorem transferred : RawEntry witness split 28535 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28535 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28535 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28535) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28535+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28535) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28535 frame ∧
      Highway (fun i => orbit v (28535+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x464
