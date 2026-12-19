import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder374 129 0xb00000000100200300000000000100000000100200300400000000000100000100200300400500600700800900000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2199
#last_grid gridOrder374 runOrder374

namespace Order374
def rule := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 108, 110, 111, 112, 117, 118, 120, 121, 122, 126, 127]
def split : Second.Split 10 := ⟨4,1,10,3,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000000100200300000000000100000000100200300400000000000100000100200300400500600700800900000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 108, 110, 111, 112, 117, 118, 120, 121, 122, 126, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=128) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 108, 110, 111, 112, 117, 118, 120, 121, 122, 126, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 2199 (start 11) gridOrder374 := runOrder374

theorem grid : Lift.gate 129 13 11 frame split 21287
    (Carrier.stop 129 schedule gridOrder374) = true := by decide +kernel

theorem entered : Lift.Entry rule 21287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,27,29⟩ 128 11 21287
    (Carrier.stop 129 schedule gridOrder374) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21287 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 108, 110, 111, 112, 117, 118, 120, 121, 122, 126, 127]

theorem transferred : RawEntry witness split 21287 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21287 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21287+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21287 frame ∧
      Highway (fun i => orbit v (21287+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order374
