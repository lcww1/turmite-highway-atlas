import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder044 148 0xa00b00000000100000000100000100000000100000000000100000100200300400000100200300400500600700800000000000100000100000000100200000100000100000000000100200000100000100200000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 4340
#last_grid gridOrder044 runOrder044

namespace Order044
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 95, 97, 100, 101, 102, 104, 106, 109, 110, 112, 114, 115, 116, 125, 130, 132, 133, 134, 136, 137, 139, 141, 142, 144, 145]
def split : Second.Split 9 := ⟨6,3,5,0,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000000100000000100000100000000100000000000100000100200300400000100200300400500600700800000000000100000100000000100200000100000100000000000100200000100000100200000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 95, 97, 100, 101, 102, 104, 106, 109, 110, 112, 114, 115, 116, 125, 130, 132, 133, 134, 136, 137, 139, 141, 142, 144, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 95, 97, 100, 101, 102, 104, 106, 109, 110, 112, 114, 115, 116, 125, 130, 132, 133, 134, 136, 137, 139, 141, 142, 144, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 4340 (start 17) gridOrder044 := runOrder044

theorem grid : Lift.gate 148 13 17 frame split 32885
    (Carrier.stop 148 schedule gridOrder044) = true := by decide +kernel

theorem entered : Lift.Entry rule 32885 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,34,41⟩ 147 17 32885
    (Carrier.stop 148 schedule gridOrder044) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32885 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32885 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 95, 97, 100, 101, 102, 104, 106, 109, 110, 112, 114, 115, 116, 125, 130, 132, 133, 134, 136, 137, 139, 141, 142, 144, 145]

theorem transferred : RawEntry witness split 32885 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32885 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32885 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32885) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32885+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32885) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32885 frame ∧
      Highway (fun i => orbit v (32885+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order044
