import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder349 202 0xb00c00d00e00f01001100000100200300400500600000100200000000100200300000100000000100000000100200000100000100200300000100200300000100200000100200300400500000000000100200300000100000100200300400000100200300000000000100000000100200000100000000100000100200000000100200000100200300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 25 "" 16384 8490
#last_grid gridOrder349 runOrder349

namespace Order349
def rule := Lift.literal 201 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 121, 123, 124, 126, 129, 130, 132, 133, 134, 138, 143, 145, 149, 150, 151, 157, 160, 164, 168, 170, 173, 174, 176, 177, 179, 183, 184, 187, 194]
def split : Second.Split 10 := ⟨4,4,2,3,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600000100200000000100200300000100000000100000000100200000100000100200300000100200300000100200000100200300400500000000000100200300000100000100200300400000100200300000000000100000000100200000100000000100000100200000000100200000100200300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 121, 123, 124, 126, 129, 130, 132, 133, 134, 138, 143, 145, 149, 150, 151, 157, 160, 164, 168, 170, 173, 174, 176, 177, 179, 183, 184, 187, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=201) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 121, 123, 124, 126, 129, 130, 132, 133, 134, 138, 143, 145, 149, 150, 151, 157, 160, 164, 168, 170, 173, 174, 176, 177, 179, 183, 184, 187, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 8490 (start 25) gridOrder349 := runOrder349

theorem grid : Lift.gate 202 18 25 frame split 65930
    (Carrier.stop 202 schedule gridOrder349) = true := by decide +kernel

theorem entered : Lift.Entry rule 65930 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-23,42,47⟩ 201 25 65930
    (Carrier.stop 202 schedule gridOrder349) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65930 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65930 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 121, 123, 124, 126, 129, 130, 132, 133, 134, 138, 143, 145, 149, 150, 151, 157, 160, 164, 168, 170, 173, 174, 176, 177, 179, 183, 184, 187, 194]

theorem transferred : RawEntry witness split 65930 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65930 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65930 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65930) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65930+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65930) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65930 frame ∧
      Highway (fun i => orbit v (65930+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order349
