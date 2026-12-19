import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder084 175 0xb00000000000000100000000000000000000100000100200300400500600700000100000000100000000000000100000100000100200000000000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 9239
#last_grid gridOrder084 runOrder084

namespace Order084
def rule := Lift.literal 174 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 137, 138, 141, 143, 145, 146, 147, 148, 150, 151, 153, 161, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173]
def split : Second.Split 10 := ⟨0,7,7,7,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-14),.east⟩
def schedule := 0xb00000000000000100000000000000000000100000100200300400500600700000100000000100000000000000100000100000100200000000000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 137, 138, 141, 143, 145, 146, 147, 148, 150, 151, 153, 161, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 137, 138, 141, 143, 145, 146, 147, 148, 150, 151, 153, 161, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 9239 (start 17) gridOrder084 := runOrder084

theorem grid : Lift.gate 175 15 17 frame split 65492
    (Carrier.stop 175 schedule gridOrder084) = true := by decide +kernel

theorem entered : Lift.Entry rule 65492 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,39,39⟩ 174 17 65492
    (Carrier.stop 175 schedule gridOrder084) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65492 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65492 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 137, 138, 141, 143, 145, 146, 147, 148, 150, 151, 153, 161, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173]

theorem transferred : RawEntry witness split 65492 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65492 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65492 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65492) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65492+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65492) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65492 frame ∧
      Highway (fun i => orbit v (65492+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order084
