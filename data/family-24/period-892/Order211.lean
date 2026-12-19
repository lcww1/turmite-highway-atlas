import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder211 151 0xb00000100200300000000100200000000100000100200000000100200000100200000000100000100200000100200000100200300400000100000000000100000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 2168
#last_grid gridOrder211 runOrder211

namespace Order211
def rule := Lift.literal 150 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 119, 122, 125, 127, 128, 131, 134, 135, 138, 140, 141, 144, 145, 149]
def split : Second.Split 10 := ⟨5,7,8,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00000100200300000000100200000000100000100200000000100200000100200000000100000100200000100200000100200300400000100000000000100000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 119, 122, 125, 127, 128, 131, 134, 135, 138, 140, 141, 144, 145, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 119, 122, 125, 127, 128, 131, 134, 135, 138, 140, 141, 144, 145, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2168 (start 15) gridOrder211 := runOrder211

theorem grid : Lift.gate 151 13 15 frame split 19969
    (Carrier.stop 151 schedule gridOrder211) = true := by decide +kernel

theorem entered : Lift.Entry rule 19969 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,26,26⟩ 150 15 19969
    (Carrier.stop 151 schedule gridOrder211) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19969 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19969 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 110, 111, 112, 114, 119, 122, 125, 127, 128, 131, 134, 135, 138, 140, 141, 144, 145, 149]

theorem transferred : RawEntry witness split 19969 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19969 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19969 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19969) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19969+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19969) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19969 frame ∧
      Highway (fun i => orbit v (19969+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order211
