import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder208 128 0xa00000100200000100000100200300000100200300000100000000000000100000100200300000100200300400500600700800000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1341
#last_grid gridOrder208 runOrder208

namespace Order208
def rule := Lift.literal 127 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 102, 106, 108, 109, 110, 111, 113, 117, 121, 123, 126]
def split : Second.Split 9 := ⟨2,4,8,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00000100200000100000100200300000100200300000100000000000000100000100200300000100200300400500600700800000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 102, 106, 108, 109, 110, 111, 113, 117, 121, 123, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=127) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 102, 106, 108, 109, 110, 111, 113, 117, 121, 123, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 1341 (start 11) gridOrder208 := runOrder208

theorem grid : Lift.gate 128 21 11 frame split 14300
    (Carrier.stop 128 schedule gridOrder208) = true := by decide +kernel

theorem entered : Lift.Entry rule 14300 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,25⟩ 127 11 14300
    (Carrier.stop 128 schedule gridOrder208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14300 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14300 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 102, 106, 108, 109, 110, 111, 113, 117, 121, 123, 126]

theorem transferred : RawEntry witness split 14300 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14300 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14300 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14300) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14300+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14300) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14300 frame ∧
      Highway (fun i => orbit v (14300+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order208
