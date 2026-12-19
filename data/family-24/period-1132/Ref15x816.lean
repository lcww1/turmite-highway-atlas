import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x816 203 0xe00f01001101201300000100200000000000100000000100200000000000000000100000100200000000100200000100000000100000100000000100200300000100000100200300000100200300400000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 16435
#last_grid gridRef15x816 runRef15x816

namespace Ref15x816
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 158, 160, 164, 165, 167, 169, 170, 172, 175, 176, 179, 181, 182, 183, 184, 185, 188, 189, 191, 192, 193, 196]
def split : Second.Split 13 := ⟨4,10,4,6,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,-26),.east⟩
def schedule := 0xe00f01001101201300000100200000000000100000000100200000000000000000100000100200000000100200000100000000100000100000000100200300000100000100200300000100200300400000000100200000000100000100200300000000100200000000100200300000000000100000100000000000000100200300000000100200300000000100200000000100200300400500000000000100200300000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 158, 160, 164, 165, 167, 169, 170, 172, 175, 176, 179, 181, 182, 183, 184, 185, 188, 189, 191, 192, 193, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 158, 160, 164, 165, 167, 169, 170, 172, 175, 176, 179, 181, 182, 183, 184, 185, 188, 189, 191, 192, 193, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 16435 (start 21) gridRef15x816 := runRef15x816

theorem grid : Lift.gate 203 15 21 frame split 117628
    (Carrier.stop 203 schedule gridRef15x816) = true := by decide +kernel

theorem entered : Lift.Entry rule 117628 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-29,47,50⟩ 202 21 117628
    (Carrier.stop 203 schedule gridRef15x816) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 117628 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 117628 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [13, 28, 43, 58, 73, 87, 89, 90, 91, 92, 93, 94, 98, 99, 100, 106, 107, 110, 111, 115, 116, 120, 121, 122, 123, 125, 127, 128, 129, 133, 134, 137, 138, 142, 144, 145, 148, 149, 154, 158, 160, 164, 165, 167, 169, 170, 172, 175, 176, 179, 181, 182, 183, 184, 185, 188, 189, 191, 192, 193, 196]

theorem transferred : RawEntry witness split 117628 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 117628 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 117628 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=117628) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (117628+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=117628) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 117628 frame ∧
      Highway (fun i => orbit v (117628+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x816
