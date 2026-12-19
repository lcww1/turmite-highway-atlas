import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder212 183 0xb00c00000100000100000000000100000000100000000000100000100000000100000000100000100200300400000000000000100000100000000000100000100200300000000000000100000000000100200000100000100000000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 10210
#last_grid gridOrder212 runOrder212

namespace Order212
def rule := Lift.literal 182 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 125, 127, 130, 131, 132, 134, 135, 136, 137, 141, 143, 144, 145, 147, 149, 150, 151, 152, 157, 159, 160, 162, 163, 165, 167, 168, 169, 171, 172, 174, 175, 176, 178, 180]
def split : Second.Split 10 := ⟨2,1,3,5,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00c00000100000100000000000100000000100000000000100000100000000100000000100000100200300400000000000000100000100000000000100000100200300000000000000100000000000100200000100000100000000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 125, 127, 130, 131, 132, 134, 135, 136, 137, 141, 143, 144, 145, 147, 149, 150, 151, 152, 157, 159, 160, 162, 163, 165, 167, 168, 169, 171, 172, 174, 175, 176, 178, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=182) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 125, 127, 130, 131, 132, 134, 135, 136, 137, 141, 143, 144, 145, 147, 149, 150, 151, 152, 157, 159, 160, 162, 163, 165, 167, 168, 169, 171, 172, 174, 175, 176, 178, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 10210 (start 21) gridOrder212 := runOrder212

theorem grid : Lift.gate 183 15 21 frame split 73758
    (Carrier.stop 183 schedule gridOrder212) = true := by decide +kernel

theorem entered : Lift.Entry rule 73758 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,46,46⟩ 182 21 73758
    (Carrier.stop 183 schedule gridOrder212) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73758 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73758 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 123, 125, 127, 130, 131, 132, 134, 135, 136, 137, 141, 143, 144, 145, 147, 149, 150, 151, 152, 157, 159, 160, 162, 163, 165, 167, 168, 169, 171, 172, 174, 175, 176, 178, 180]

theorem transferred : RawEntry witness split 73758 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73758 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73758 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73758) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73758+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=73758) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73758 frame ∧
      Highway (fun i => orbit v (73758+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order212
