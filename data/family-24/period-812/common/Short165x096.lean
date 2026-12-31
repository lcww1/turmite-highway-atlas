import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort165x096 191 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300000100000000100200300000000000000000100000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 10388
#last_grid gridShort165x096 runShort165x096

namespace Short165x096
def rule := Lift.literal 190 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 157, 159, 163, 174, 185]
def split : Second.Split 9 := ⟨5,6,3,1,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00000100200300400500600700800900a00000100200300000100000000100200300000000000000000100000000000000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 157, 159, 163, 174, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=190) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 157, 159, 163, 174, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 10388 (start 22) gridShort165x096 := runShort165x096

theorem grid : Lift.gate 191 21 22 frame split 69239
    (Carrier.stop 191 schedule gridShort165x096) = true := by decide +kernel

theorem entered : Lift.Entry rule 69239 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,44,41⟩ 190 22 69239
    (Carrier.stop 191 schedule gridShort165x096) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69239 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69239 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 144, 145, 146, 148, 149, 150, 151, 152, 156, 157, 159, 163]

theorem transferred : RawEntry witness split 69239 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69239 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69239 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69239) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69239+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=69239) transferred.1.lift transferred.2

theorem length : witness.turns.length = 165 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short165x096
