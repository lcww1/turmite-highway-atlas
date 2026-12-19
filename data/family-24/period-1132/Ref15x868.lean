import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x868 170 0xe00000000000000000000000100000100200000000000100000000000000000100000100200300400000000000100200300000000100200300000100000000000100000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 3907
#last_grid gridRef15x868 runRef15x868

namespace Ref15x868
def rule := Lift.literal 169 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 140, 141, 142, 147, 149, 150, 151, 152, 153, 155, 156, 157, 160, 162, 163, 164, 165, 166, 167, 168]
def split : Second.Split 13 := ⟨5,9,13,5,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000000000000000000100000100200000000000100000000000000000100000100200300400000000000100200300000000100200300000100000000000100000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 140, 141, 142, 147, 149, 150, 151, 152, 153, 155, 156, 157, 160, 162, 163, 164, 165, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=169) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 140, 141, 142, 147, 149, 150, 151, 152, 153, 155, 156, 157, 160, 162, 163, 164, 165, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3907 (start 14) gridRef15x868 := runRef15x868

theorem grid : Lift.gate 170 16 14 frame split 38771
    (Carrier.stop 170 schedule gridRef15x868) = true := by decide +kernel

theorem entered : Lift.Entry rule 38771 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,32,33⟩ 169 14 38771
    (Carrier.stop 170 schedule gridRef15x868) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38771 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38771 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 127, 128, 129, 131, 135, 136, 140, 141, 142, 147, 149, 150, 151, 152, 153, 155, 156, 157, 160, 162, 163, 164, 165, 166, 167, 168]

theorem transferred : RawEntry witness split 38771 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38771 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38771 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38771) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38771+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38771) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38771 frame ∧
      Highway (fun i => orbit v (38771+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x868
