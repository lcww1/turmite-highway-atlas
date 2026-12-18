import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder162 146 0xa00b00000000000100200300400000000100200000000000100200000100000100200300000100000100200300400500000000000100000100200000100200000100200300400500600700800900000000000100200000000100000100200000100200000000100200000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3414
#last_grid gridOrder162 runOrder162

namespace Order162
def rule := Lift.literal 145 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 130, 131, 132, 135, 136, 141, 142, 143]
def split : Second.Split 9 := ⟨4,7,7,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00b00000000000100200300400000000100200000000000100200000100000100200300000100000100200300400500000000000100000100200000100200000100200300400500600700800900000000000100200000000100000100200000100200000000100200000100000000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 130, 131, 132, 135, 136, 141, 142, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=145) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 130, 131, 132, 135, 136, 141, 142, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 3414 (start 12) gridOrder162 := runOrder162

theorem grid : Lift.gate 146 25 12 frame split 27058
    (Carrier.stop 146 schedule gridOrder162) = true := by decide +kernel

theorem entered : Lift.Entry rule 27058 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,29,35⟩ 145 12 27058
    (Carrier.stop 146 schedule gridOrder162) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27058 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27058 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 73, 75, 78, 79, 82, 85, 87, 88, 91, 92, 93, 103, 106, 109, 111, 112, 113, 119, 121, 125, 127, 130, 131, 132, 135, 136, 141, 142, 143]

theorem transferred : RawEntry witness split 27058 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27058 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27058 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27058) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27058+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27058) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27058 frame ∧
      Highway (fun i => orbit v (27058+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order162
