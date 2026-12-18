import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder191 135 0xa00b00c00d00000100000000100000000100200000000000100000000100200300000000000000000000100200000000100000100000100200300400500600000100000100000000100200300000000100000100200300400500000100000000000100200300400000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 3818
#last_grid gridOrder191 runOrder191

namespace Order191
def rule := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 99, 101, 103, 104, 107, 108, 109, 110, 111, 112, 116, 117, 119, 120, 121, 124, 125, 127, 128, 130]
def split : Second.Split 9 := ⟨2,3,1,4,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00b00c00d00000100000000100000000100200000000000100000000100200300000000000000000000100200000000100000100000100200300400500600000100000100000000100200300000000100000100200300400500000100000000000100200300400000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 99, 101, 103, 104, 107, 108, 109, 110, 111, 112, 116, 117, 119, 120, 121, 124, 125, 127, 128, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 99, 101, 103, 104, 107, 108, 109, 110, 111, 112, 116, 117, 119, 120, 121, 124, 125, 127, 128, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 3818 (start 17) gridOrder191 := runOrder191

theorem grid : Lift.gate 135 24 17 frame split 31454
    (Carrier.stop 135 schedule gridOrder191) = true := by decide +kernel

theorem entered : Lift.Entry rule 31454 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,34,32⟩ 134 17 31454
    (Carrier.stop 135 schedule gridOrder191) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31454 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31454 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 70, 71, 72, 74, 80, 82, 83, 87, 88, 90, 92, 99, 101, 103, 104, 107, 108, 109, 110, 111, 112, 116, 117, 119, 120, 121, 124, 125, 127, 128, 130]

theorem transferred : RawEntry witness split 31454 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31454 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31454 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31454) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31454+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31454) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31454 frame ∧
      Highway (fun i => orbit v (31454+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order191
