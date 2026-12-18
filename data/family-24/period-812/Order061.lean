import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder061 118 0xa00b00000100200300400500600700800900a00b00000100200300400500600700800900000000100000000100200300000000100000000000000000000000100000000100200300000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1927
#last_grid gridOrder061 runOrder061

namespace Order061
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 103, 115]
def split : Second.Split 9 := ⟨6,1,8,0,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00b00000100200300400500600700800900a00b00000100200300400500600700800900000000100000000100200300000000100000000000000000000000100000000100200300000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 103, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 103, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 1927 (start 12) gridOrder061 := runOrder061

theorem grid : Lift.gate 118 21 12 frame split 20544
    (Carrier.stop 118 schedule gridOrder061) = true := by decide +kernel

theorem entered : Lift.Entry rule 20544 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,28,31⟩ 117 12 20544
    (Carrier.stop 118 schedule gridOrder061) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20544 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20544 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 103]

theorem transferred : RawEntry witness split 20544 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20544 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20544 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20544) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20544+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20544) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20544 frame ∧
      Highway (fun i => orbit v (20544+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order061
