import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder149 95 0xa00b00c00d00e00000000000000100200300000100000000100200000000000000100000000000100200300400500000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1827
#last_grid gridOrder149 runOrder149

namespace Order149
def rule := Lift.literal 94 [9, 20, 31, 42, 53, 63, 69, 70, 71, 73, 74, 75, 76, 79, 80, 82, 86, 87, 88, 89]
def split : Second.Split 9 := ⟨1,6,9,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00000000000000100200300000100000000100200000000000000100000000000100200300400500000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 95 schedule :=
  Lift.checked (k:=94) (rs:=[9, 20, 31, 42, 53, 63, 69, 70, 71, 73, 74, 75, 76, 79, 80, 82, 86, 87, 88, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=94) (rs:=[9, 20, 31, 42, 53, 63, 69, 70, 71, 73, 74, 75, 76, 79, 80, 82, 86, 87, 88, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 95 schedule 1827 (start 14) gridOrder149 := runOrder149

theorem grid : Lift.gate 95 13 14 frame split 18711
    (Carrier.stop 95 schedule gridOrder149) = true := by decide +kernel

theorem entered : Lift.Entry rule 18711 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,25,30⟩ 94 14 18711
    (Carrier.stop 95 schedule gridOrder149) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18711 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18711 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 89 [9, 20, 31, 42, 53, 63, 69, 70, 71, 73, 74, 75, 76, 79, 80, 82, 86, 87, 88, 89]

theorem transferred : RawEntry witness split 18711 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18711 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18711 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18711) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18711+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18711) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18711 frame ∧
      Highway (fun i => orbit v (18711+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order149
