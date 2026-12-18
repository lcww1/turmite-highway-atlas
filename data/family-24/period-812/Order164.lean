import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder164 120 0xa00b00c00000000100000100200300400500600700800000000000100000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 2926
#last_grid gridOrder164 runOrder164

namespace Order164
def rule := Lift.literal 119 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 103, 104, 113, 115, 116]
def split : Second.Split 9 := ⟨4,7,5,2,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00000000100000100200300400500600700800000000000100000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 103, 104, 113, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 103, 104, 113, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2926 (start 16) gridOrder164 := runOrder164

theorem grid : Lift.gate 120 13 16 frame split 25397
    (Carrier.stop 120 schedule gridOrder164) = true := by decide +kernel

theorem entered : Lift.Entry rule 25397 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,30,34⟩ 119 16 25397
    (Carrier.stop 120 schedule gridOrder164) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25397 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25397 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 103, 104, 113, 115, 116]

theorem transferred : RawEntry witness split 25397 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25397 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25397 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25397) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25397+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25397) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25397 frame ∧
      Highway (fun i => orbit v (25397+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order164
