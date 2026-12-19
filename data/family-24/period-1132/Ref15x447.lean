import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x447 165 0xe00f00000000100200300400000100200300400000000100000000000100200300000000100000000100000000100200300000100000000000100000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3231
#last_grid gridRef15x447 runRef15x447

namespace Ref15x447
def rule := Lift.literal 164 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 146, 147, 148, 150, 151, 156, 161, 162]
def split : Second.Split 13 := ⟨2,7,13,8,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100200300400000100200300400000000100000000000100200300000000100000000100000000100200300000100000000000100000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 146, 147, 148, 150, 151, 156, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=164) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 146, 147, 148, 150, 151, 156, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 3231 (start 14) gridRef15x447 := runRef15x447

theorem grid : Lift.gate 165 13 14 frame split 40683
    (Carrier.stop 165 schedule gridRef15x447) = true := by decide +kernel

theorem entered : Lift.Entry rule 40683 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,35,32⟩ 164 14 40683
    (Carrier.stop 165 schedule gridRef15x447) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40683 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40683 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 138, 139, 141, 142, 146, 147, 148, 150, 151, 156, 161, 162]

theorem transferred : RawEntry witness split 40683 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40683 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40683 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40683) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40683+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40683) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40683 frame ∧
      Highway (fun i => orbit v (40683+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x447
