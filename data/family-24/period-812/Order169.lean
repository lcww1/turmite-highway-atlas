import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder169 111 0xa00b00c00d00e00000100000000100000100000100000100200300000000000100200000100200300400500600000100200000000000100200300400500000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1495
#last_grid gridOrder169 runOrder169

namespace Order169
def rule := Lift.literal 110 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 80, 87, 90, 91, 92, 96, 98, 100, 102, 103, 105]
def split : Second.Split 9 := ⟨2,0,9,4,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00b00c00d00e00000100000000100000100000100000100200300000000000100200000100200300400500600000100200000000000100200300400500000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 80, 87, 90, 91, 92, 96, 98, 100, 102, 103, 105]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 80, 87, 90, 91, 92, 96, 98, 100, 102, 103, 105]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 1495 (start 11) gridOrder169 := runOrder169

theorem grid : Lift.gate 111 13 11 frame split 14823
    (Carrier.stop 111 schedule gridOrder169) = true := by decide +kernel

theorem entered : Lift.Entry rule 14823 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,23,28⟩ 110 11 14823
    (Carrier.stop 111 schedule gridOrder169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14823 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14823 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 75, 76, 77, 80, 87, 90, 91, 92, 96, 98, 100, 102, 103, 105]

theorem transferred : RawEntry witness split 14823 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14823 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14823 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14823) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14823+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14823) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14823 frame ∧
      Highway (fun i => orbit v (14823+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order169
