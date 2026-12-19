import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder299 146 0xb00000100200000000000100000100000000000100200300000100200300000000000100000000000100200300400500600000000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 3186
#last_grid gridOrder299 runOrder299

namespace Order299
def rule := Lift.literal 145 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 129, 133, 134, 135, 137, 139, 140, 141, 144]
def split : Second.Split 10 := ⟨4,8,8,3,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00000100200000000000100000100000000000100200300000100200300000000000100000000000100200300400500600000000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 129, 133, 134, 135, 137, 139, 140, 141, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 129, 133, 134, 135, 137, 139, 140, 141, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 3186 (start 15) gridOrder299 := runOrder299

theorem grid : Lift.gate 146 13 15 frame split 25329
    (Carrier.stop 146 schedule gridOrder299) = true := by decide +kernel

theorem entered : Lift.Entry rule 25329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,28,28⟩ 145 15 25329
    (Carrier.stop 146 schedule gridOrder299) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25329 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 129, 133, 134, 135, 137, 139, 140, 141, 144]

theorem transferred : RawEntry witness split 25329 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25329 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25329+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25329 frame ∧
      Highway (fun i => orbit v (25329+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order299
