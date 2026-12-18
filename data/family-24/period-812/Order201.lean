import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder201 148 0xa00000000000100200000100000000100200300400500000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 2677
#last_grid gridOrder201 runOrder201

namespace Order201
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 138, 139, 141, 144, 145, 146]
def split : Second.Split 9 := ⟨4,3,8,2,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00000000000100200000100000000100200300400500000000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 138, 139, 141, 144, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 138, 139, 141, 144, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 2677 (start 18) gridOrder201 := runOrder201

theorem grid : Lift.gate 148 22 18 frame split 24768
    (Carrier.stop 148 schedule gridOrder201) = true := by decide +kernel

theorem entered : Lift.Entry rule 24768 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-16,34,29⟩ 147 18 24768
    (Carrier.stop 148 schedule gridOrder201) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24768 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24768 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 130, 131, 132, 138, 139, 141, 144, 145, 146]

theorem transferred : RawEntry witness split 24768 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24768 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24768 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24768) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24768+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24768) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24768 frame ∧
      Highway (fun i => orbit v (24768+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order201
