import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x769 201 0xe00000000000000100200300400000100000100200300400500600000100200300400500000100000000100200000100000100200000000000100000000100000100000100000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 4715
#last_grid gridRef15x769 runRef15x769

namespace Ref15x769
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 163, 164, 165, 168, 170, 173, 174, 176, 182, 189, 191, 196, 197, 198, 199]
def split : Second.Split 13 := ⟨4,6,13,6,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000000000100200300400000100000100200300400500600000100200300400500000100000000100200000100000100200000000000100000000100000100000100000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 163, 164, 165, 168, 170, 173, 174, 176, 182, 189, 191, 196, 197, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 163, 164, 165, 168, 170, 173, 174, 176, 182, 189, 191, 196, 197, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 4715 (start 16) gridRef15x769 := runRef15x769

theorem grid : Lift.gate 201 13 16 frame split 41515
    (Carrier.stop 201 schedule gridRef15x769) = true := by decide +kernel

theorem entered : Lift.Entry rule 41515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,31,30⟩ 200 16 41515
    (Carrier.stop 201 schedule gridRef15x769) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41515 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 163, 164, 165, 168, 170, 173, 174, 176, 182, 189, 191, 196, 197, 198, 199]

theorem transferred : RawEntry witness split 41515 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41515 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41515+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=41515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41515 frame ∧
      Highway (fun i => orbit v (41515+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x769
