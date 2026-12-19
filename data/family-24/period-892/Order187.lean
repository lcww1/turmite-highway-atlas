import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder187 179 0xb00000000100200000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200000100200000000000000100000000000000100000000000100000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 6024
#last_grid gridOrder187 runOrder187

namespace Order187
def rule := Lift.literal 178 [10, 22, 34, 46, 58, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 90, 93, 95, 96, 97, 98, 110, 122, 134, 146, 158, 169, 170, 171, 173, 176, 177]
def split : Second.Split 10 := ⟨6,0,10,1,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-16),.south⟩
def schedule := 0xb00000000100200000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000000100000100200000100200000000000000100000000000000100000000000100000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 90, 93, 95, 96, 97, 98, 110, 122, 134, 146, 158, 169, 170, 171, 173, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 90, 93, 95, 96, 97, 98, 110, 122, 134, 146, 158, 169, 170, 171, 173, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 6024 (start 20) gridOrder187 := runOrder187

theorem grid : Lift.gate 179 14 20 frame split 42765
    (Carrier.stop 179 schedule gridOrder187) = true := by decide +kernel

theorem entered : Lift.Entry rule 42765 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,35,34⟩ 178 20 42765
    (Carrier.stop 179 schedule gridOrder187) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42765 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42765 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [10, 22, 34, 46, 58, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 90, 93, 95, 96, 97, 98, 110, 122, 134, 146, 158, 169, 170, 171, 173, 176, 177]

theorem transferred : RawEntry witness split 42765 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42765 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42765 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42765) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42765+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42765) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42765 frame ∧
      Highway (fun i => orbit v (42765+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order187
