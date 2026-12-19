import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x672 157 0xe00f01000000100000000000100000100200300400000000000100200300000000100200000100200300000000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2669
#last_grid gridRef15x672 runRef15x672

namespace Ref15x672
def rule := Lift.literal 156 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 132, 135, 136, 140, 141, 142, 147, 149, 150, 151, 153]
def split : Second.Split 13 := ⟨6,11,13,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000100000000000100000100200300400000000000100200300000000100200000100200300000000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 132, 135, 136, 140, 141, 142, 147, 149, 150, 151, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=156) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 132, 135, 136, 140, 141, 142, 147, 149, 150, 151, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 2669 (start 11) gridRef15x672 := runRef15x672

theorem grid : Lift.gate 157 17 11 frame split 36199
    (Carrier.stop 157 schedule gridRef15x672) = true := by decide +kernel

theorem entered : Lift.Entry rule 36199 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-22,32,34⟩ 156 11 36199
    (Carrier.stop 157 schedule gridRef15x672) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36199 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36199 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 128, 132, 135, 136, 140, 141, 142, 147, 149, 150, 151, 153]

theorem transferred : RawEntry witness split 36199 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36199 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36199 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36199) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36199+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=36199) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36199 frame ∧
      Highway (fun i => orbit v (36199+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x672
