import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder188 124 0xa00000000100000000100000100200300400000000100200300400500600000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1410
#last_grid gridOrder188 runOrder188

namespace Order188
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 110, 111, 116, 118, 119, 121, 122]
def split : Second.Split 9 := ⟨4,5,1,2,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00000000100000000100000100200300400000000100200300400500600000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 110, 111, 116, 118, 119, 121, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 110, 111, 116, 118, 119, 121, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 1410 (start 11) gridOrder188 := runOrder188

theorem grid : Lift.gate 124 18 11 frame split 14542
    (Carrier.stop 124 schedule gridOrder188) = true := by decide +kernel

theorem entered : Lift.Entry rule 14542 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,28,23⟩ 123 11 14542
    (Carrier.stop 124 schedule gridOrder188) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14542 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14542 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 122 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 110, 111, 116, 118, 119, 121, 122]

theorem transferred : RawEntry witness split 14542 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14542 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14542 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14542) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14542+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14542) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14542 frame ∧
      Highway (fun i => orbit v (14542+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order188
