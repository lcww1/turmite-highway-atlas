import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder235 155 0xa00000000100200300400500600000100000100000000100200000000100000000100000100000100200000000100200300000100000000100000000100000100200000000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 4043
#last_grid gridOrder235 runOrder235

namespace Order235
def rule := Lift.literal 154 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 110, 113, 115, 116, 118, 119, 121, 125, 126, 129, 131, 133, 134, 136, 137, 140, 141, 143, 145, 152, 153]
def split : Second.Split 9 := ⟨4,0,4,2,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000000100200300400500600000100000100000000100200000000100000000100000100000100200000000100200300000100000000100000000100000100200000000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 110, 113, 115, 116, 118, 119, 121, 125, 126, 129, 131, 133, 134, 136, 137, 140, 141, 143, 145, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=154) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 110, 113, 115, 116, 118, 119, 121, 125, 126, 129, 131, 133, 134, 136, 137, 140, 141, 143, 145, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 4043 (start 19) gridOrder235 := runOrder235

theorem grid : Lift.gate 155 13 19 frame split 29759
    (Carrier.stop 155 schedule gridOrder235) = true := by decide +kernel

theorem entered : Lift.Entry rule 29759 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,29,34⟩ 154 19 29759
    (Carrier.stop 155 schedule gridOrder235) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29759 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29759 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 110, 113, 115, 116, 118, 119, 121, 125, 126, 129, 131, 133, 134, 136, 137, 140, 141, 143, 145, 152, 153]

theorem transferred : RawEntry witness split 29759 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29759 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29759 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=29759) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29759+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=29759) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29759 frame ∧
      Highway (fun i => orbit v (29759+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order235
