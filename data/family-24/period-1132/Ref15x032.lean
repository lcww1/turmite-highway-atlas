import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x032 156 0xe00f01001101201300000000000000100000000000100000100000100000100000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3763
#last_grid gridRef15x032 runRef15x032

namespace Ref15x032
def rule := Lift.literal 155 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149]
def split : Second.Split 13 := ⟨0,2,4,10,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01001101201300000000000000100000000000100000100000100000100000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=155) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 3763 (start 14) gridRef15x032 := runRef15x032

theorem grid : Lift.gate 156 13 14 frame split 35411
    (Carrier.stop 156 schedule gridRef15x032) = true := by decide +kernel

theorem entered : Lift.Entry rule 35411 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,29,33⟩ 155 14 35411
    (Carrier.stop 156 schedule gridRef15x032) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35411 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35411 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149]

theorem transferred : RawEntry witness split 35411 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35411 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35411 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35411) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35411+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35411) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35411 frame ∧
      Highway (fun i => orbit v (35411+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x032
