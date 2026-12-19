import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x460 204 0xe00f01000000100000000000100000100200300000000000100000100000100000100200300400500000000100200300400000100000000000000100000000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3538
#last_grid gridRef15x460 runRef15x460

namespace Ref15x460
def rule := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 163, 165, 166, 167, 168, 170, 175, 176, 182, 184, 186, 188, 189, 190, 194, 196, 197, 198, 200]
def split : Second.Split 13 := ⟨8,3,1,2,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xe00f01000000100000000000100000100200300000000000100000100000100000100200300400500000000100200300400000100000000000000100000000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 163, 165, 166, 167, 168, 170, 175, 176, 182, 184, 186, 188, 189, 190, 194, 196, 197, 198, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 163, 165, 166, 167, 168, 170, 175, 176, 182, 184, 186, 188, 189, 190, 194, 196, 197, 198, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 3538 (start 14) gridRef15x460 := runRef15x460

theorem grid : Lift.gate 204 16 14 frame split 40178
    (Carrier.stop 204 schedule gridRef15x460) = true := by decide +kernel

theorem entered : Lift.Entry rule 40178 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,37,33⟩ 203 14 40178
    (Carrier.stop 204 schedule gridRef15x460) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40178 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40178 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 163, 165, 166, 167, 168, 170, 175, 176, 182, 184, 186, 188, 189, 190, 194, 196, 197, 198, 200]

theorem transferred : RawEntry witness split 40178 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40178 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40178 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40178) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40178+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40178) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40178 frame ∧
      Highway (fun i => orbit v (40178+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x460
