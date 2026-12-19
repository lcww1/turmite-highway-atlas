import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder175 178 0xb00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000000100000100000000100000000100000100200000100200300000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 4733
#last_grid gridOrder175 runOrder175

namespace Order175
def rule := Lift.literal 177 [10, 22, 34, 46, 58, 72, 73, 74, 78, 79, 83, 86, 88, 89, 91, 92, 94, 96, 97, 110, 122, 134, 146, 158, 173]
def split : Second.Split 10 := ⟨1,6,10,6,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-10),.east⟩
def schedule := 0xb00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000000100000100000000100000000100000100200000100200300000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[10, 22, 34, 46, 58, 72, 73, 74, 78, 79, 83, 86, 88, 89, 91, 92, 94, 96, 97, 110, 122, 134, 146, 158, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=177) (rs:=[10, 22, 34, 46, 58, 72, 73, 74, 78, 79, 83, 86, 88, 89, 91, 92, 94, 96, 97, 110, 122, 134, 146, 158, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4733 (start 23) gridOrder175 := runOrder175

theorem grid : Lift.gate 178 21 23 frame split 44444
    (Carrier.stop 178 schedule gridOrder175) = true := by decide +kernel

theorem entered : Lift.Entry rule 44444 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-19,35,39⟩ 177 23 44444
    (Carrier.stop 178 schedule gridOrder175) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44444 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44444 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [10, 22, 34, 46, 58, 72, 73, 74, 78, 79, 83, 86, 88, 89, 91, 92, 94, 96, 97, 110, 122, 134, 146, 158]

theorem transferred : RawEntry witness split 44444 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44444 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44444 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44444) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44444+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44444) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44444 frame ∧
      Highway (fun i => orbit v (44444+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order175
