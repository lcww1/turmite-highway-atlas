import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x060 181 0xe00f00000100200300400000100000000100000100200000000000100000000000100200300400000100200300400500000000100000000000000100000100000000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 4921
#last_grid gridRef15x060 runRef15x060

namespace Ref15x060
def rule := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 154, 159, 160, 161, 163, 164, 165, 168, 170, 171, 173, 178]
def split : Second.Split 13 := ⟨0,4,4,10,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000100200300400000100000000100000100200000000000100000000000100200300400000100200300400500000000100000000000000100000100000000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 154, 159, 160, 161, 163, 164, 165, 168, 170, 171, 173, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 154, 159, 160, 161, 163, 164, 165, 168, 170, 171, 173, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 4921 (start 14) gridRef15x060 := runRef15x060

theorem grid : Lift.gate 181 16 14 frame split 42167
    (Carrier.stop 181 schedule gridRef15x060) = true := by decide +kernel

theorem entered : Lift.Entry rule 42167 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,29,37⟩ 180 14 42167
    (Carrier.stop 181 schedule gridRef15x060) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42167 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42167 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 138, 140, 142, 143, 144, 145, 147, 148, 154, 159, 160, 161, 163, 164, 165, 168, 170, 171, 173, 178]

theorem transferred : RawEntry witness split 42167 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42167 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42167 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42167) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42167+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42167) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42167 frame ∧
      Highway (fun i => orbit v (42167+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x060
