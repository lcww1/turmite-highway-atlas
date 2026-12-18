import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder125 137 0xa00b00000000000000100200300400000100000000100000100200000100200300000100200300000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 3245
#last_grid gridOrder125 runOrder125

namespace Order125
def rule := Lift.literal 136 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 124, 126, 131, 132, 133, 134]
def split : Second.Split 9 := ⟨5,3,4,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00000000000000100200300400000100000000100000100200000100200300000100200300000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 124, 126, 131, 132, 133, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 124, 126, 131, 132, 133, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 3245 (start 19) gridOrder125 := runOrder125

theorem grid : Lift.gate 137 13 19 frame split 25567
    (Carrier.stop 137 schedule gridOrder125) = true := by decide +kernel

theorem entered : Lift.Entry rule 25567 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,31,28⟩ 136 19 25567
    (Carrier.stop 137 schedule gridOrder125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25567 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25567 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 114, 118, 121, 123, 124, 126, 131, 132, 133, 134]

theorem transferred : RawEntry witness split 25567 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25567 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25567 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25567) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25567+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25567) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25567 frame ∧
      Highway (fun i => orbit v (25567+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order125
