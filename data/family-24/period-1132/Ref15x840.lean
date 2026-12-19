import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x840 183 0xe00000100200300400500600700000000000000100000100200000100200300000000100200300400500000100000100000000000000000100200300400500600700000100000000100000100000000100200000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2733
#last_grid gridRef15x840 runRef15x840

namespace Ref15x840
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 130, 131, 133, 135, 136, 138, 146, 147, 148, 149, 150, 152, 154, 160, 161, 165, 168, 170, 171, 172, 173, 181]
def split : Second.Split 13 := ⟨5,11,13,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200300400500600700000000000000100000100200000100200300000000100200300400500000100000100000000000000000100200300400500600700000100000000100000100000000100200000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 130, 131, 133, 135, 136, 138, 146, 147, 148, 149, 150, 152, 154, 160, 161, 165, 168, 170, 171, 172, 173, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 130, 131, 133, 135, 136, 138, 146, 147, 148, 149, 150, 152, 154, 160, 161, 165, 168, 170, 171, 172, 173, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 2733 (start 11) gridRef15x840 := runRef15x840

theorem grid : Lift.gate 183 13 11 frame split 29707
    (Carrier.stop 183 schedule gridRef15x840) = true := by decide +kernel

theorem entered : Lift.Entry rule 29707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,30⟩ 182 11 29707
    (Carrier.stop 183 schedule gridRef15x840) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29707 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 130, 131, 133, 135, 136, 138, 146, 147, 148, 149, 150, 152, 154, 160, 161, 165, 168, 170, 171, 172, 173, 181]

theorem transferred : RawEntry witness split 29707 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29707 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29707+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29707 frame ∧
      Highway (fun i => orbit v (29707+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x840
