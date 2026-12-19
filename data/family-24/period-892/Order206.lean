import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder206 181 0xb00c00d00e00f00000000100000100200300000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 7862
#last_grid gridOrder206 runOrder206

namespace Order206
def rule := Lift.literal 180 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 166, 167, 168, 172, 174, 175]
def split : Second.Split 10 := ⟨5,8,2,2,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,9),.north⟩
def schedule := 0xb00c00d00e00f00000000100000100200300000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000100000100200300000100200000100000000100000000000100200300400000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 166, 167, 168, 172, 174, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=180) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 166, 167, 168, 172, 174, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 7862 (start 18) gridOrder206 := runOrder206

theorem grid : Lift.gate 181 13 18 frame split 58231
    (Carrier.stop 181 schedule gridOrder206) = true := by decide +kernel

theorem entered : Lift.Entry rule 58231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-26,36,37⟩ 180 18 58231
    (Carrier.stop 181 schedule gridOrder206) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58231 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 175 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 84, 85, 87, 90, 94, 96, 99, 110, 122, 134, 146, 158, 166, 167, 168, 172, 174, 175]

theorem transferred : RawEntry witness split 58231 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58231 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=58231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58231+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=58231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58231 frame ∧
      Highway (fun i => orbit v (58231+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order206
