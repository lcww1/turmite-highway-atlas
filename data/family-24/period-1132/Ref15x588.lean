import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x588 187 0xe00f00000000000100200300400000000100000100000100200000000100000000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4645
#last_grid gridRef15x588 runRef15x588

namespace Ref15x588
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 172, 174, 176, 177, 182, 183, 184]
def split : Second.Split 13 := ⟨7,5,13,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000000100200300400000000100000100000100200000000100000000000100000000100200300400000000000100200300000000000100000000000100000000000100200300000100200000000000000000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 172, 174, 176, 177, 182, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 172, 174, 176, 177, 182, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 4645 (start 13) gridRef15x588 := runRef15x588

theorem grid : Lift.gate 187 13 13 frame split 45571
    (Carrier.stop 187 schedule gridRef15x588) = true := by decide +kernel

theorem entered : Lift.Entry rule 45571 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,29,40⟩ 186 13 45571
    (Carrier.stop 187 schedule gridRef15x588) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45571 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45571 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 136, 140, 141, 142, 144, 145, 146, 148, 149, 150, 154, 155, 156, 161, 162, 164, 165, 166, 168, 169, 172, 174, 176, 177, 182, 183, 184]

theorem transferred : RawEntry witness split 45571 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45571 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45571 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45571) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45571+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45571) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45571 frame ∧
      Highway (fun i => orbit v (45571+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x588
