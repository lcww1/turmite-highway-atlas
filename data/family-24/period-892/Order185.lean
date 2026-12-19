import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder185 168 0xb00c00d00000100200000000100000100200300400500000000100200000100200300000100200000100200000100200000100200300400000000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 5206
#last_grid gridOrder185 runOrder185

namespace Order185
def rule := Lift.literal 167 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 135, 138, 141, 144, 148, 151, 152, 158, 160, 161, 164]
def split : Second.Split 10 := ⟨6,1,1,1,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00d00000100200000000100000100200300400500000000100200000100200300000100200000100200000100200000100200300400000000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 135, 138, 141, 144, 148, 151, 152, 158, 160, 161, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=167) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 135, 138, 141, 144, 148, 151, 152, 158, 160, 161, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 5206 (start 13) gridOrder185 := runOrder185

theorem grid : Lift.gate 168 20 13 frame split 41682
    (Carrier.stop 168 schedule gridOrder185) = true := by decide +kernel

theorem entered : Lift.Entry rule 41682 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,35,38⟩ 167 13 41682
    (Carrier.stop 168 schedule gridOrder185) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41682 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41682 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 135, 138, 141, 144, 148, 151, 152, 158, 160, 161, 164]

theorem transferred : RawEntry witness split 41682 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41682 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41682 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41682) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41682+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41682) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41682 frame ∧
      Highway (fun i => orbit v (41682+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order185
