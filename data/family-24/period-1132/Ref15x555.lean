import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x555 156 0xe00f01000000100200300000000100200300400500000000100200300000000000100000000000100200000100200000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 3048
#last_grid gridRef15x555 runRef15x555

namespace Ref15x555
def rule := Lift.literal 155 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 130, 131, 132, 134, 135, 136, 140, 141, 147, 148, 152]
def split : Second.Split 13 := ⟨3,3,9,7,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00f01000000100200300000000100200300400500000000100200300000000000100000000000100200000100200000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 130, 131, 132, 134, 135, 136, 140, 141, 147, 148, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=155) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 130, 131, 132, 134, 135, 136, 140, 141, 147, 148, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 3048 (start 13) gridRef15x555 := runRef15x555

theorem grid : Lift.gate 156 13 13 frame split 26909
    (Carrier.stop 156 schedule gridRef15x555) = true := by decide +kernel

theorem entered : Lift.Entry rule 26909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,25,27⟩ 155 13 26909
    (Carrier.stop 156 schedule gridRef15x555) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26909 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 127, 130, 131, 132, 134, 135, 136, 140, 141, 147, 148, 152]

theorem transferred : RawEntry witness split 26909 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26909 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26909+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26909) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26909 frame ∧
      Highway (fun i => orbit v (26909+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x555
