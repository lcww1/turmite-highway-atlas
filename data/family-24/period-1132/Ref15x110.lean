import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x110 179 0xe00f00000100000100200300000100200000000100200300000000000100200000100200300000100200300400500000000100000000000000000000000100000000100000100000100200300400500000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 3787
#last_grid gridRef15x110 runRef15x110

namespace Ref15x110
def rule := Lift.literal 178 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 131, 133, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 147, 153, 157, 160, 161, 162, 166, 167, 170, 174, 176]
def split : Second.Split 13 := ⟨10,4,1,0,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00f00000100000100200300000100200000000100200300000000000100200000100200300000100200300400500000000100000000000000000000000100000000100000100000100200300400500000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 131, 133, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 147, 153, 157, 160, 161, 162, 166, 167, 170, 174, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=178) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 131, 133, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 147, 153, 157, 160, 161, 162, 166, 167, 170, 174, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 3787 (start 22) gridRef15x110 := runRef15x110

theorem grid : Lift.gate 179 13 22 frame split 37775
    (Carrier.stop 179 schedule gridRef15x110) = true := by decide +kernel

theorem entered : Lift.Entry rule 37775 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,29,33⟩ 178 22 37775
    (Carrier.stop 179 schedule gridRef15x110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37775 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37775 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 131, 133, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 147, 153, 157, 160, 161, 162, 166, 167, 170, 174, 176]

theorem transferred : RawEntry witness split 37775 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37775 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37775 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37775) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37775+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=37775) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37775 frame ∧
      Highway (fun i => orbit v (37775+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x110
