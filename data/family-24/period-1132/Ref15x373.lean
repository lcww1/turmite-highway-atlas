import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x373 201 0xe00f00000000100200300000100200300400500600000000100000000000100000000100200300400000000100200300400500600000000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7713
#last_grid gridRef15x373 runRef15x373

namespace Ref15x373
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 172, 173, 178, 179, 181, 182, 183, 185, 186, 193, 197, 198]
def split : Second.Split 13 := ⟨8,9,4,2,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000100200300000100200300400500600000000100000000000100000000100200300400000000100200300400500600000000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 172, 173, 178, 179, 181, 182, 183, 185, 186, 193, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 172, 173, 178, 179, 181, 182, 183, 185, 186, 193, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 7713 (start 17) gridRef15x373 := runRef15x373

theorem grid : Lift.gate 201 13 17 frame split 56511
    (Carrier.stop 201 schedule gridRef15x373) = true := by decide +kernel

theorem entered : Lift.Entry rule 56511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,37,33⟩ 200 17 56511
    (Carrier.stop 201 schedule gridRef15x373) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56511 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56511 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 165, 172, 173, 178, 179, 181, 182, 183, 185, 186, 193, 197, 198]

theorem transferred : RawEntry witness split 56511 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56511 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56511 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56511) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56511+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56511) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56511 frame ∧
      Highway (fun i => orbit v (56511+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x373
