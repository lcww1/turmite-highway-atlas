import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x001 199 0xe00f01000000000000100000000000100200000100200000100200000100000100000000000100000100200000000000100000100000000000100200000000100000100000100200300000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4990
#last_grid gridRef15x001 runRef15x001

namespace Ref15x001
def rule := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 153, 155, 157, 158, 161, 162, 163, 165, 167, 168, 169, 172, 174, 175, 176, 178, 180, 183, 186, 189, 190, 191, 193, 194, 195]
def split : Second.Split 13 := ⟨0,0,1,10,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01000000000000100000000000100200000100200000100200000100000100000000000100000100200000000000100000100000000000100200000000100000100000100200300000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 153, 155, 157, 158, 161, 162, 163, 165, 167, 168, 169, 172, 174, 175, 176, 178, 180, 183, 186, 189, 190, 191, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=198) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 153, 155, 157, 158, 161, 162, 163, 165, 167, 168, 169, 172, 174, 175, 176, 178, 180, 183, 186, 189, 190, 191, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 4990 (start 13) gridRef15x001 := runRef15x001

theorem grid : Lift.gate 199 15 13 frame split 45841
    (Carrier.stop 199 schedule gridRef15x001) = true := by decide +kernel

theorem entered : Lift.Entry rule 45841 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-23,30,35⟩ 198 13 45841
    (Carrier.stop 199 schedule gridRef15x001) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45841 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45841 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 153, 155, 157, 158, 161, 162, 163, 165, 167, 168, 169, 172, 174, 175, 176, 178, 180, 183, 186, 189, 190, 191, 193, 194, 195]

theorem transferred : RawEntry witness split 45841 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45841 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45841 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45841) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45841+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45841) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45841 frame ∧
      Highway (fun i => orbit v (45841+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x001
