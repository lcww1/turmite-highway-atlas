import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x754 237 0xe00000100200300000100000100200300400500600700800000100000100000000100000100200300400500600700000100200000000100200300000000100200300400000100000000000100200300400500600000000000100200000000100200300400000000100000000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 11509
#last_grid gridRef15x754 runRef15x754

namespace Ref15x754
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 174, 175, 178, 179, 180, 187, 188, 189, 191, 196, 197, 201, 202, 205, 213, 215, 216, 218, 220, 229, 231, 235]
def split : Second.Split 13 := ⟨4,5,12,6,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xe00000100200300000100000100200300400500600700800000100000100000000100000100200300400500600700000100200000000100200300000000100200300400000100000000000100200300400500600000000000100200000000100200300400000000100000000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 174, 175, 178, 179, 180, 187, 188, 189, 191, 196, 197, 201, 202, 205, 213, 215, 216, 218, 220, 229, 231, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 174, 175, 178, 179, 180, 187, 188, 189, 191, 196, 197, 201, 202, 205, 213, 215, 216, 218, 220, 229, 231, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 11509 (start 13) gridRef15x754 := runRef15x754

theorem grid : Lift.gate 237 13 13 frame split 83203
    (Carrier.stop 237 schedule gridRef15x754) = true := by decide +kernel

theorem entered : Lift.Entry rule 83203 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-22,31,52⟩ 236 13 83203
    (Carrier.stop 237 schedule gridRef15x754) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83203 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83203 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 174, 175, 178, 179, 180, 187, 188, 189, 191, 196, 197, 201, 202, 205, 213, 215, 216, 218, 220, 229, 231, 235]

theorem transferred : RawEntry witness split 83203 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83203 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83203 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83203) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83203+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83203) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83203 frame ∧
      Highway (fun i => orbit v (83203+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x754
