import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder045 167 0xb00c00d00000100200000100200300400500600000100200300000100000000100200000100200000000000100000000100000000100200000000000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2207
#last_grid gridOrder045 runOrder045

namespace Order045
def rule := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 125, 126, 127, 128, 129, 132, 133, 135, 136, 138, 139, 140, 143, 146, 147, 149, 153, 160, 163]
def split : Second.Split 10 := ⟨7,4,9,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xb00c00d00000100200000100200300400500600000100200300000100000000100200000100200000000000100000000100000000100200000000000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 125, 126, 127, 128, 129, 132, 133, 135, 136, 138, 139, 140, 143, 146, 147, 149, 153, 160, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 125, 126, 127, 128, 129, 132, 133, 135, 136, 138, 139, 140, 143, 146, 147, 149, 153, 160, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 2207 (start 11) gridOrder045 := runOrder045

theorem grid : Lift.gate 167 21 11 frame split 22592
    (Carrier.stop 167 schedule gridOrder045) = true := by decide +kernel

theorem entered : Lift.Entry rule 22592 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,29,31⟩ 166 11 22592
    (Carrier.stop 167 schedule gridOrder045) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22592 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22592 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 125, 126, 127, 128, 129, 132, 133, 135, 136, 138, 139, 140, 143, 146, 147, 149, 153, 160, 163]

theorem transferred : RawEntry witness split 22592 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22592 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22592 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22592) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22592+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22592) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22592 frame ∧
      Highway (fun i => orbit v (22592+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order045
