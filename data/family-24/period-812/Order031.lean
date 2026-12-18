import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder031 137 0xa00b00000100000000100200000000100000100200000000000000100200300000000000000000000100200000100000100200300000100000000000100000100200000100000100000100000100200300400500600700000100000100000100000100200300000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2332
#last_grid gridOrder031 runOrder031

namespace Order031
def rule := Lift.literal 136 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 95, 97, 98, 99, 101, 105, 107, 110, 111, 112, 113, 114, 115, 119, 120, 121, 122, 125, 127, 128, 131, 132, 134]
def split : Second.Split 9 := ⟨0,3,1,6,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00b00000100000000100200000000100000100200000000000000100200300000000000000000000100200000100000100200300000100000000000100000100200000100000100000100000100200300400500600700000100000100000100000100200300000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 95, 97, 98, 99, 101, 105, 107, 110, 111, 112, 113, 114, 115, 119, 120, 121, 122, 125, 127, 128, 131, 132, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 95, 97, 98, 99, 101, 105, 107, 110, 111, 112, 113, 114, 115, 119, 120, 121, 122, 125, 127, 128, 131, 132, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 2332 (start 15) gridOrder031 := runOrder031

theorem grid : Lift.gate 137 22 15 frame split 22286
    (Carrier.stop 137 schedule gridOrder031) = true := by decide +kernel

theorem entered : Lift.Entry rule 22286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,32,31⟩ 136 15 22286
    (Carrier.stop 137 schedule gridOrder031) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22286 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 95, 97, 98, 99, 101, 105, 107, 110, 111, 112, 113, 114, 115, 119, 120, 121, 122, 125, 127, 128, 131, 132, 134]

theorem transferred : RawEntry witness split 22286 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22286 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22286+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22286 frame ∧
      Highway (fun i => orbit v (22286+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order031
