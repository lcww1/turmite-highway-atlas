import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder137 186 0xb00000000000000100000000100200300400000000000000000000000000100000100200300400500600700000000100200000000100000000100200300000100000100200300400000100200000100000000000000000100200300400500000000100000100000100000100000100000000000000000100000000100000100200000000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 13072
#last_grid gridOrder137 runOrder137

namespace Order137
def rule := Lift.literal 185 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 171, 172, 173, 178, 179, 181, 182, 183, 184]
def split : Second.Split 10 := ⟨1,3,5,6,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00000000000000100000000100200300400000000000000000000000000100000100200300400500600700000000100200000000100000000100200300000100000100200300400000100200000100000000000000000100200300400500000000100000100000100000100000100000000000000000100000000100000100200000000100200300400000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 171, 172, 173, 178, 179, 181, 182, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 171, 172, 173, 178, 179, 181, 182, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 13072 (start 23) gridOrder137 := runOrder137

theorem grid : Lift.gate 186 16 23 frame split 70732
    (Carrier.stop 186 schedule gridOrder137) = true := by decide +kernel

theorem entered : Lift.Entry rule 70732 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,41,42⟩ 185 23 70732
    (Carrier.stop 186 schedule gridOrder137) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70732 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70732 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 98, 99, 102, 104, 105, 107, 108, 109, 110, 111, 113, 115, 117, 119, 121, 122, 128, 129, 130, 131, 132, 134, 137, 142, 144, 148, 149, 151, 152, 155, 156, 164, 166, 167, 168, 169, 170, 171, 172, 173, 178, 179, 181, 182, 183, 184]

theorem transferred : RawEntry witness split 70732 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70732 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70732 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70732) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70732+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70732) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70732 frame ∧
      Highway (fun i => orbit v (70732+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order137
