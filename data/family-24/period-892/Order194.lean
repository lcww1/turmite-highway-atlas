import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder194 215 0xb00000000100000000100200000000100000000000100000000100000100200000100200000100000100000000000000000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 31 "" 16384 9155
#last_grid gridOrder194 runOrder194

namespace Order194
def rule := Lift.literal 214 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 178, 181, 182, 183, 184, 185, 186, 188, 190, 193, 196, 198, 199, 201, 202, 203, 205, 206, 209, 210, 212, 213]
def split : Second.Split 10 := ⟨6,0,3,1,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-15),.south⟩
def schedule := 0xb00000000100000000100200000000100000000000100000000100000100200000100200000100000100000000000000000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 178, 181, 182, 183, 184, 185, 186, 188, 190, 193, 196, 198, 199, 201, 202, 203, 205, 206, 209, 210, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=214) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 178, 181, 182, 183, 184, 185, 186, 188, 190, 193, 196, 198, 199, 201, 202, 203, 205, 206, 209, 210, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 9155 (start 31) gridOrder194 := runOrder194

theorem grid : Lift.gate 215 13 31 frame split 83763
    (Carrier.stop 215 schedule gridOrder194) = true := by decide +kernel

theorem entered : Lift.Entry rule 83763 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-16,48,47⟩ 214 31 83763
    (Carrier.stop 215 schedule gridOrder194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83763 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83763 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 178, 181, 182, 183, 184, 185, 186, 188, 190, 193, 196, 198, 199, 201, 202, 203, 205, 206, 209, 210, 212, 213]

theorem transferred : RawEntry witness split 83763 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83763 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83763 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=83763) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83763+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=83763) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83763 frame ∧
      Highway (fun i => orbit v (83763+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order194
