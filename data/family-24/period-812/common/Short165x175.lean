import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x175 169 0xa00b00c00d00e00000000100200000000100200300000100000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 8111
#last_grid gridShort165x175 runShort165x175

namespace Short165x175
def rule := Lift.literal 168 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163]
def split : Second.Split 9 := ⟨4,6,4,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00c00d00e00000000100200000000100200300000100000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=168) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 8111 (start 17) gridShort165x175 := runShort165x175

theorem grid : Lift.gate 169 13 17 frame split 51451
    (Carrier.stop 169 schedule gridShort165x175) = true := by decide +kernel

theorem entered : Lift.Entry rule 51451 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,38,39⟩ 168 17 51451
    (Carrier.stop 169 schedule gridShort165x175) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51451 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51451 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163]

theorem transferred : RawEntry witness split 51451 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51451 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51451 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51451) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51451+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51451) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x175
