import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder297 130 0xb00000100200300400000000100200300000000100200300400500000100200300400000100200300400500600700000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1567
#last_grid gridOrder297 runOrder297

namespace Order297
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 106, 111, 117, 118, 122, 123, 128]
def split : Second.Split 10 := ⟨4,8,10,3,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100200300400000000100200300000000100200300400500000100200300400000100200300400500600700000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 106, 111, 117, 118, 122, 123, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 106, 111, 117, 118, 122, 123, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 1567 (start 11) gridOrder297 := runOrder297

theorem grid : Lift.gate 130 13 11 frame split 15999
    (Carrier.stop 130 schedule gridOrder297) = true := by decide +kernel

theorem entered : Lift.Entry rule 15999 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 129 11 15999
    (Carrier.stop 130 schedule gridOrder297) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15999 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15999 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 106, 111, 117, 118, 122, 123, 128]

theorem transferred : RawEntry witness split 15999 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15999 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15999 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15999) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15999+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15999) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15999 frame ∧
      Highway (fun i => orbit v (15999+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order297
