import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder307 122 0xb00c00d00e00f00000100200300400000000000100200300400000000100200300400000000000100000100200300000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1922
#last_grid gridOrder307 runOrder307

namespace Order307
def rule := Lift.literal 121 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 94, 96, 97, 98, 103, 104, 109, 110, 111, 116]
def split : Second.Split 10 := ⟨4,8,0,3,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00c00d00e00f00000100200300400000000000100200300400000000100200300400000000000100000100200300000000100000000000000000000000000100200300400500600700000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 122 schedule :=
  Lift.checked (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 94, 96, 97, 98, 103, 104, 109, 110, 111, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=121) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 94, 96, 97, 98, 103, 104, 109, 110, 111, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 122 schedule 1922 (start 12) gridOrder307 := runOrder307

theorem grid : Lift.gate 122 13 12 frame split 18489
    (Carrier.stop 122 schedule gridOrder307) = true := by decide +kernel

theorem entered : Lift.Entry rule 18489 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,26,28⟩ 121 12 18489
    (Carrier.stop 122 schedule gridOrder307) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18489 ≤ 121 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18489 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [10, 22, 34, 46, 58, 69, 70, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 94, 96, 97, 98, 103, 104, 109, 110, 111, 116]

theorem transferred : RawEntry witness split 18489 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18489 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18489 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18489) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18489+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18489) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 121 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18489 frame ∧
      Highway (fun i => orbit v (18489+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=121) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order307
