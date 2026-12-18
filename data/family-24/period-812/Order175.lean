import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder175 170 0xa00000100000100200000000100200000000100200300000100000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 7973
#last_grid gridOrder175 runOrder175

namespace Order175
def rule := Lift.literal 169 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163, 166, 168]
def split : Second.Split 9 := ⟨4,6,4,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000100000100200000000100200000000100200300000100000000100200300400500600700800000000100000100000000000100200000000100200000100200300000100200000000100000100000100200300400500600000000000000000000100200000000100200300400500600700000100000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=169) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 7973 (start 17) gridOrder175 := runOrder175

theorem grid : Lift.gate 170 13 17 frame split 50759
    (Carrier.stop 170 schedule gridOrder175) = true := by decide +kernel

theorem entered : Lift.Entry rule 50759 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,38,39⟩ 169 17 50759
    (Carrier.stop 170 schedule gridOrder175) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50759 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50759 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 92, 100, 101, 104, 105, 106, 107, 108, 109, 116, 118, 120, 121, 124, 128, 131, 132, 135, 136, 137, 139, 141, 142, 151, 152, 154, 158, 159, 162, 163, 166, 168]

theorem transferred : RawEntry witness split 50759 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50759 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50759 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50759) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50759+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50759) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50759 frame ∧
      Highway (fun i => orbit v (50759+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order175
