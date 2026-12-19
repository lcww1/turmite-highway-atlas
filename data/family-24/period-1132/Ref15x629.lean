import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x629 164 0xe00f00000000100000100000100200300400500600000100200300000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 2503
#last_grid gridRef15x629 runRef15x629

namespace Ref15x629
def rule := Lift.literal 163 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161]
def split : Second.Split 13 := ⟨3,8,13,7,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000100000100000100200300400500600000100200300000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=163) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2503 (start 12) gridRef15x629 := runRef15x629

theorem grid : Lift.gate 164 13 12 frame split 31311
    (Carrier.stop 164 schedule gridRef15x629) = true := by decide +kernel

theorem entered : Lift.Entry rule 31311 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,27,30⟩ 163 12 31311
    (Carrier.stop 164 schedule gridRef15x629) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31311 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31311 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 149, 156, 158, 160, 161]

theorem transferred : RawEntry witness split 31311 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31311 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31311 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31311) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31311+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31311) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31311 frame ∧
      Highway (fun i => orbit v (31311+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x629
