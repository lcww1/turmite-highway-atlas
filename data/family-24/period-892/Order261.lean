import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder261 135 0xb00c00000000000100200300400000000100000000000000000100200300000100200300400000000000000000100200300400500600000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 2227
#last_grid gridOrder261 runOrder261

namespace Order261
def rule := Lift.literal 134 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 105, 106, 107, 108, 109, 114, 118, 119, 120, 121, 122, 124, 125, 130, 131, 132]
def split : Second.Split 10 := ⟨5,3,2,2,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00000000000100200300400000000100000000000000000100200300000100200300400000000000000000100200300400500600000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 105, 106, 107, 108, 109, 114, 118, 119, 120, 121, 122, 124, 125, 130, 131, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=134) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 105, 106, 107, 108, 109, 114, 118, 119, 120, 121, 122, 124, 125, 130, 131, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 2227 (start 18) gridOrder261 := runOrder261

theorem grid : Lift.gate 135 13 18 frame split 22475
    (Carrier.stop 135 schedule gridOrder261) = true := by decide +kernel

theorem entered : Lift.Entry rule 22475 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,32,27⟩ 134 18 22475
    (Carrier.stop 135 schedule gridOrder261) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22475 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22475 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 105, 106, 107, 108, 109, 114, 118, 119, 120, 121, 122, 124, 125, 130, 131, 132]

theorem transferred : RawEntry witness split 22475 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22475 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22475 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22475) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22475+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22475) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22475 frame ∧
      Highway (fun i => orbit v (22475+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order261
