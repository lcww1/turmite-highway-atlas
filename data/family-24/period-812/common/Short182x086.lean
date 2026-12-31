import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runShort182x086 185 0xa00b00c00000000000000100000100000000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 7018
#last_grid gridShort182x086 runShort182x086

namespace Short182x086
def rule := Lift.literal 184 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181]
def split : Second.Split 9 := ⟨5,7,3,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00000000000000100000100000000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=184) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7018 (start 21) gridShort182x086 := runShort182x086

theorem grid : Lift.gate 185 21 21 frame split 51723
    (Carrier.stop 185 schedule gridShort182x086) = true := by decide +kernel

theorem entered : Lift.Entry rule 51723 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,41,38⟩ 184 21 51723
    (Carrier.stop 185 schedule gridShort182x086) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51723 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51723 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181]

theorem transferred : RawEntry witness split 51723 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51723 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51723 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51723) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51723+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51723) transferred.1.lift transferred.2

theorem length : witness.turns.length = 182 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end Short182x086
