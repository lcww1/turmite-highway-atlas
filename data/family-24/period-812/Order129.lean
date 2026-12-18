import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder129 134 0xa00000100000000100200000000000100000000000000100000100000000100200300000100200000100200000100200000100000000000000000100200300400500600700000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 2562
#last_grid gridOrder129 runOrder129

namespace Order129
def rule := Lift.literal 133 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 96, 97, 98, 99, 101, 104, 107, 110, 114, 115, 117, 119, 120, 121, 122, 124, 125, 126, 129, 130, 132]
def split : Second.Split 9 := ⟨5,3,0,1,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xa00000100000000100200000000000100000000000000100000100000000100200300000100200000100200000100200000100000000000000000100200300400500600700000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 96, 97, 98, 99, 101, 104, 107, 110, 114, 115, 117, 119, 120, 121, 122, 124, 125, 126, 129, 130, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 96, 97, 98, 99, 101, 104, 107, 110, 114, 115, 117, 119, 120, 121, 122, 124, 125, 126, 129, 130, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 2562 (start 11) gridOrder129 := runOrder129

theorem grid : Lift.gate 134 14 11 frame split 19981
    (Carrier.stop 134 schedule gridOrder129) = true := by decide +kernel

theorem entered : Lift.Entry rule 19981 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,28,28⟩ 133 11 19981
    (Carrier.stop 134 schedule gridOrder129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19981 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19981 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 96, 97, 98, 99, 101, 104, 107, 110, 114, 115, 117, 119, 120, 121, 122, 124, 125, 126, 129, 130, 132]

theorem transferred : RawEntry witness split 19981 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19981 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19981 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19981) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19981+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19981) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19981 frame ∧
      Highway (fun i => orbit v (19981+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order129
