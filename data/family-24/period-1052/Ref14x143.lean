import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x143 180 0xd00e00f01001101201300000000100200300000100200300000000000100000100200300400000100200300000000000000100000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 4925
#last_grid gridRef14x143 runRef14x143

namespace Ref14x143
def rule := Lift.literal 179 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 116, 118, 120, 122, 123, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 141, 145, 147, 148, 149, 150, 154, 159, 161, 162, 163, 167, 171, 172]
def split : Second.Split 12 := ⟨8,10,12,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01001101201300000000100200300000100200300000000000100000100200300400000100200300000000000000100000100200300000100200000000000000100000000000000000000000100200300000000100000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 116, 118, 120, 122, 123, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 141, 145, 147, 148, 149, 150, 154, 159, 161, 162, 163, 167, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=179) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 116, 118, 120, 122, 123, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 141, 145, 147, 148, 149, 150, 154, 159, 161, 162, 163, 167, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 4925 (start 14) gridRef14x143 := runRef14x143

theorem grid : Lift.gate 180 16 14 frame split 51299
    (Carrier.stop 180 schedule gridRef14x143) = true := by decide +kernel

theorem entered : Lift.Entry rule 51299 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,33,41⟩ 179 14 51299
    (Carrier.stop 180 schedule gridRef14x143) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51299 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51299 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 116, 118, 120, 122, 123, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 141, 145, 147, 148, 149, 150, 154, 159, 161, 162, 163, 167, 171, 172]

theorem transferred : RawEntry witness split 51299 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51299 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51299 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=51299) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51299+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=51299) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51299 frame ∧
      Highway (fun i => orbit v (51299+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x143
