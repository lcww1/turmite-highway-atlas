import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder155 201 0xb00000100200000000100200300000100200000000100000000000100200300000000100200300400000100000100200300000000100200000000100200000100200000100000000000000100200000100200300400500600700000000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 5023
#last_grid gridOrder155 runOrder155

namespace Order155
def rule := Lift.literal 200 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 159, 162, 163, 166, 167, 171, 173, 178, 179, 183, 184, 185, 187, 188, 191, 195, 196, 199]
def split : Second.Split 10 := ⟨6,3,9,1,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xb00000100200000000100200300000100200000000100000000000100200300000000100200300400000100000100200300000000100200000000100200000100200000100000000000000100200000100200300400500600700000000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 159, 162, 163, 166, 167, 171, 173, 178, 179, 183, 184, 185, 187, 188, 191, 195, 196, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=200) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 159, 162, 163, 166, 167, 171, 173, 178, 179, 183, 184, 185, 187, 188, 191, 195, 196, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 5023 (start 16) gridOrder155 := runOrder155

theorem grid : Lift.gate 201 19 16 frame split 41404
    (Carrier.stop 201 schedule gridOrder155) = true := by decide +kernel

theorem entered : Lift.Entry rule 41404 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,36,38⟩ 200 16 41404
    (Carrier.stop 201 schedule gridOrder155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41404 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41404 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 134, 137, 138, 139, 140, 148, 151, 152, 153, 154, 156, 159, 162, 163, 166, 167, 171, 173, 178, 179, 183, 184, 185, 187, 188, 191, 195, 196, 199]

theorem transferred : RawEntry witness split 41404 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41404 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41404 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41404) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41404+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41404) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41404 frame ∧
      Highway (fun i => orbit v (41404+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order155
