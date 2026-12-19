import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x643 164 0xe00000100000100200300000100200300000000100200000100200000100000100000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 2697
#last_grid gridRef15x643 runRef15x643

namespace Ref15x643
def rule := Lift.literal 163 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 143, 145, 148, 151, 152, 156, 160, 162]
def split : Second.Split 13 := ⟨3,9,13,7,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100000100200300000100200300000000100200000100200000100000100000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 143, 145, 148, 151, 152, 156, 160, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 143, 145, 148, 151, 152, 156, 160, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2697 (start 12) gridRef15x643 := runRef15x643

theorem grid : Lift.gate 164 13 12 frame split 32603
    (Carrier.stop 164 schedule gridRef15x643) = true := by decide +kernel

theorem entered : Lift.Entry rule 32603 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,27,30⟩ 163 12 32603
    (Carrier.stop 164 schedule gridRef15x643) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32603 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32603 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 143, 145, 148, 151, 152, 156, 160, 162]

theorem transferred : RawEntry witness split 32603 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32603 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32603 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32603) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32603+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=32603) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32603 frame ∧
      Highway (fun i => orbit v (32603+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x643
