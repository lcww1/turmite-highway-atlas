import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x586 214 0xe00f01000000000000000100000000000100200000100200000000100000100200000100200300400500600700800000000100200300000100200000100200000100000100200000100000100200000000100000100000100000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 6514
#last_grid gridRef15x586 runRef15x586

namespace Ref15x586
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 164, 166, 169, 171, 174, 177, 181, 182, 191, 194, 196, 197, 200, 203, 204, 205, 207, 208, 209, 210]
def split : Second.Split 13 := ⟨7,6,1,3,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01000000000000000100000000000100200000100200000000100000100200000100200300400500600700800000000100200300000100200000100200000100000100200000100000100200000000100000100000100000100000000100000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 164, 166, 169, 171, 174, 177, 181, 182, 191, 194, 196, 197, 200, 203, 204, 205, 207, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 164, 166, 169, 171, 174, 177, 181, 182, 191, 194, 196, 197, 200, 203, 204, 205, 207, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 6514 (start 13) gridRef15x586 := runRef15x586

theorem grid : Lift.gate 214 13 13 frame split 57149
    (Carrier.stop 214 schedule gridRef15x586) = true := by decide +kernel

theorem entered : Lift.Entry rule 57149 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-21,38,33⟩ 213 13 57149
    (Carrier.stop 214 schedule gridRef15x586) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57149 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57149 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 151, 152, 154, 156, 158, 160, 161, 164, 166, 169, 171, 174, 177, 181, 182, 191, 194, 196, 197, 200, 203, 204, 205, 207, 208, 209, 210]

theorem transferred : RawEntry witness split 57149 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57149 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57149 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57149) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57149+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57149) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57149 frame ∧
      Highway (fun i => orbit v (57149+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x586
