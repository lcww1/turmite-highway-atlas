import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x625 154 0xe00f01000000000100200300000000100200000000100200000100200000100000100200300000000100000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3124
#last_grid gridRef15x625 runRef15x625

namespace Ref15x625
def rule := Lift.literal 153 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 128, 132, 134, 137, 140, 141, 144, 145, 149, 150]
def split : Second.Split 13 := ⟨3,8,9,7,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00f01000000000100200300000000100200000000100200000100200000100000100200300000000100000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 128, 132, 134, 137, 140, 141, 144, 145, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=153) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 128, 132, 134, 137, 140, 141, 144, 145, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 3124 (start 14) gridRef15x625 := runRef15x625

theorem grid : Lift.gate 154 18 14 frame split 30873
    (Carrier.stop 154 schedule gridRef15x625) = true := by decide +kernel

theorem entered : Lift.Entry rule 30873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-20,29,34⟩ 153 14 30873
    (Carrier.stop 154 schedule gridRef15x625) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30873 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30873 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 127, 128, 132, 134, 137, 140, 141, 144, 145, 149, 150]

theorem transferred : RawEntry witness split 30873 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30873 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30873 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30873) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30873+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30873) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30873 frame ∧
      Highway (fun i => orbit v (30873+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x625
