import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x056 174 0xe00f01000000100200300000100200300400000000100200300000100000000100000100200000100200000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 3710
#last_grid gridRef15x056 runRef15x056

namespace Ref15x056
def rule := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 148, 151, 153, 154, 156, 160, 161, 166, 170]
def split : Second.Split 13 := ⟨0,4,0,10,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01000000100200300000100200300400000000100200300000100000000100000100200000100200000100200300000000100000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 148, 151, 153, 154, 156, 160, 161, 166, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=173) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 148, 151, 153, 154, 156, 160, 161, 166, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 3710 (start 12) gridRef15x056 := runRef15x056

theorem grid : Lift.gate 174 13 12 frame split 39425
    (Carrier.stop 174 schedule gridRef15x056) = true := by decide +kernel

theorem entered : Lift.Entry rule 39425 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,28,33⟩ 173 12 39425
    (Carrier.stop 174 schedule gridRef15x056) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39425 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39425 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 140, 141, 145, 148, 151, 153, 154, 156, 160, 161, 166, 170]

theorem transferred : RawEntry witness split 39425 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39425 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39425 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39425) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39425+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39425) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39425 frame ∧
      Highway (fun i => orbit v (39425+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x056
