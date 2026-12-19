import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x615 163 0xe00f01000000100000000000000100200300000100200000100200000000000100000100000000100200300400000000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2179
#last_grid gridRef15x615 runRef15x615

namespace Ref15x615
def rule := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 132, 137, 138, 140, 142, 143, 144, 147, 150, 154, 155, 156, 157, 159]
def split : Second.Split 13 := ⟨3,7,13,7,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000100000000000000100200300000100200000100200000000000100000100000000100200300400000000100000100200300000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 132, 137, 138, 140, 142, 143, 144, 147, 150, 154, 155, 156, 157, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 132, 137, 138, 140, 142, 143, 144, 147, 150, 154, 155, 156, 157, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 2179 (start 11) gridRef15x615 := runRef15x615

theorem grid : Lift.gate 163 13 11 frame split 27243
    (Carrier.stop 163 schedule gridRef15x615) = true := by decide +kernel

theorem entered : Lift.Entry rule 27243 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,30⟩ 162 11 27243
    (Carrier.stop 163 schedule gridRef15x615) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27243 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27243 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 129, 131, 132, 137, 138, 140, 142, 143, 144, 147, 150, 154, 155, 156, 157, 159]

theorem transferred : RawEntry witness split 27243 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27243 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27243 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27243) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27243+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27243) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27243 frame ∧
      Highway (fun i => orbit v (27243+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x615
