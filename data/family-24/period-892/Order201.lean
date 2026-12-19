import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder201 186 0xb00000100000100000100200000000000100200300000000100000000100000100000100000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 12926
#last_grid gridOrder201 runOrder201

namespace Order201
def rule := Lift.literal 185 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 163, 165, 167, 168, 170, 171, 175, 176, 177, 180, 182, 184]
def split : Second.Split 10 := ⟨2,0,3,5,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00000100000100000100200000000000100200300000000100000000100000100000100000100000100200000000100000100000100000000100000000100200300000100200000100000100000000100000000100000000100000100000000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 163, 165, 167, 168, 170, 171, 175, 176, 177, 180, 182, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 163, 165, 167, 168, 170, 171, 175, 176, 177, 180, 182, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 12926 (start 19) gridOrder201 := runOrder201

theorem grid : Lift.gate 186 19 19 frame split 84542
    (Carrier.stop 186 schedule gridOrder201) = true := by decide +kernel

theorem entered : Lift.Entry rule 84542 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-24,40,49⟩ 185 19 84542
    (Carrier.stop 186 schedule gridOrder201) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84542 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84542 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 110, 118, 122, 123, 125, 127, 128, 130, 131, 133, 134, 136, 138, 141, 145, 146, 148, 149, 151, 153, 155, 156, 159, 161, 163, 165, 167, 168, 170, 171, 175, 176, 177, 180, 182, 184]

theorem transferred : RawEntry witness split 84542 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84542 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84542 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=84542) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84542+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=84542) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84542 frame ∧
      Highway (fun i => orbit v (84542+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order201
