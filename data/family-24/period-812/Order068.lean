import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder068 132 0xa00000100000100000100000100000000100200000100000000100200300400000100000100000000100200300400500600700800900a00b00000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1800
#last_grid gridOrder068 runOrder068

namespace Order068
def rule := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 105, 106, 108, 110, 115, 116, 118, 121, 122, 124, 126, 128, 130]
def split : Second.Split 9 := ⟨6,1,1,0,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xa00000100000100000100000100000000100200000100000000100200300400000100000100000000100200300400500600700800900a00b00000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 105, 106, 108, 110, 115, 116, 118, 121, 122, 124, 126, 128, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 105, 106, 108, 110, 115, 116, 118, 121, 122, 124, 126, 128, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 1800 (start 11) gridOrder068 := runOrder068

theorem grid : Lift.gate 132 16 11 frame split 17286
    (Carrier.stop 132 schedule gridOrder068) = true := by decide +kernel

theorem entered : Lift.Entry rule 17286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,24⟩ 131 11 17286
    (Carrier.stop 132 schedule gridOrder068) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17286 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 105, 106, 108, 110, 115, 116, 118, 121, 122, 124, 126, 128, 130]

theorem transferred : RawEntry witness split 17286 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17286 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17286+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=17286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17286 frame ∧
      Highway (fun i => orbit v (17286+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order068
