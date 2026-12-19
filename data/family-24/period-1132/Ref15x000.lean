import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x000 160 0xe00f01001101201300000000100000100000100200000000100200000000000000000000000100200000000100200000100200300000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2447
#last_grid gridRef15x000 runRef15x000

namespace Ref15x000
def rule := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 128, 131, 132, 135, 136, 137, 138, 139, 140, 141, 144, 145, 148, 150, 152, 153]
def split : Second.Split 13 := ⟨10,11,13,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01001101201300000000100000100000100200000000100200000000000000000000000100200000000100200000100200300000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 128, 131, 132, 135, 136, 137, 138, 139, 140, 141, 144, 145, 148, 150, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=159) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 128, 131, 132, 135, 136, 137, 138, 139, 140, 141, 144, 145, 148, 150, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2447 (start 11) gridRef15x000 := runRef15x000

theorem grid : Lift.gate 160 13 11 frame split 30331
    (Carrier.stop 160 schedule gridRef15x000) = true := by decide +kernel

theorem entered : Lift.Entry rule 30331 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,28,30⟩ 159 11 30331
    (Carrier.stop 160 schedule gridRef15x000) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30331 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30331 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 128, 131, 132, 135, 136, 137, 138, 139, 140, 141, 144, 145, 148, 150, 152, 153]

theorem transferred : RawEntry witness split 30331 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30331 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30331 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30331) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30331+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30331) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30331 frame ∧
      Highway (fun i => orbit v (30331+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x000
