import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder154 127 0xb00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000000000100200300000100200000100000000000000000100000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1802
#last_grid gridOrder154 runOrder154

namespace Order154
def rule := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 80, 81, 82, 83, 84, 86, 89, 93, 94, 95, 96, 97, 98, 99, 110, 122]
def split : Second.Split 10 := ⟨1,5,0,6,3,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,3),.north⟩
def schedule := 0xb00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000000000100200300000100200000100000000000000000100000100000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 80, 81, 82, 83, 84, 86, 89, 93, 94, 95, 96, 97, 98, 99, 110, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 80, 81, 82, 83, 84, 86, 89, 93, 94, 95, 96, 97, 98, 99, 110, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 1802 (start 11) gridOrder154 := runOrder154

theorem grid : Lift.gate 127 14 11 frame split 17719
    (Carrier.stop 127 schedule gridOrder154) = true := by decide +kernel

theorem entered : Lift.Entry rule 17719 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,26⟩ 126 11 17719
    (Carrier.stop 127 schedule gridOrder154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17719 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17719 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 72, 76, 78, 80, 81, 82, 83, 84, 86, 89, 93, 94, 95, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 17719 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17719 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17719 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=17719) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17719+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=17719) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17719 frame ∧
      Highway (fun i => orbit v (17719+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order154
