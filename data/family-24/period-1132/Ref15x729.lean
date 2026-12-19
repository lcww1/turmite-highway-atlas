import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x729 192 0xe00f01000000000100200000000100200300400500000100200300000000100200300000000100200300400500000000100000000100000100200000100000000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 5186
#last_grid gridRef15x729 runRef15x729

namespace Ref15x729
def rule := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 150, 152, 155, 157, 158, 160, 161, 167, 168, 172, 173, 177, 183, 184, 187, 188]
def split : Second.Split 13 := ⟨6,7,12,4,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00f01000000000100200000000100200300400500000100200300000000100200300000000100200300400500000000100000000100000100200000100000000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 150, 152, 155, 157, 158, 160, 161, 167, 168, 172, 173, 177, 183, 184, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=191) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 150, 152, 155, 157, 158, 160, 161, 167, 168, 172, 173, 177, 183, 184, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 5186 (start 13) gridRef15x729 := runRef15x729

theorem grid : Lift.gate 192 30 13 frame split 47718
    (Carrier.stop 192 schedule gridRef15x729) = true := by decide +kernel

theorem entered : Lift.Entry rule 47718 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,34,36⟩ 191 13 47718
    (Carrier.stop 192 schedule gridRef15x729) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47718 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47718 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 150, 152, 155, 157, 158, 160, 161, 167, 168, 172, 173, 177, 183, 184, 187, 188]

theorem transferred : RawEntry witness split 47718 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47718 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47718 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47718) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47718+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47718) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47718 frame ∧
      Highway (fun i => orbit v (47718+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x729
