import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder333 168 0xb00000000100200300400500600700000000000100200000100000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300000000000100200000000100000100200300000000100200000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 41 "" 16384 6846
#last_grid gridOrder333 runOrder333

namespace Order333
def rule := Lift.literal 167 [10, 22, 34, 46, 58, 71, 74, 76, 77, 78, 81, 82, 86, 88, 89, 92, 93, 94, 98, 110, 122, 134, 146, 148, 150, 152, 155, 156, 157, 165, 166]
def split : Second.Split 10 := ⟨3,3,3,4,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-8),.south⟩
def schedule := 0xb00000000100200300400500600700000000000100200000100000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300000000000100200000000100000100200300000000100200000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 77, 78, 81, 82, 86, 88, 89, 92, 93, 94, 98, 110, 122, 134, 146, 148, 150, 152, 155, 156, 157, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=167) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 77, 78, 81, 82, 86, 88, 89, 92, 93, 94, 98, 110, 122, 134, 146, 148, 150, 152, 155, 156, 157, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 6846 (start 41) gridOrder333 := runOrder333

theorem grid : Lift.gate 168 14 41 frame split 69241
    (Carrier.stop 168 schedule gridOrder333) = true := by decide +kernel

theorem entered : Lift.Entry rule 69241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-37,-10,60,42⟩ 167 41 69241
    (Carrier.stop 168 schedule gridOrder333) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69241 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [10, 22, 34, 46, 58, 71, 74, 76, 77, 78, 81, 82, 86, 88, 89, 92, 93, 94, 98, 110, 122, 134, 146, 148, 150, 152, 155, 156, 157, 165, 166]

theorem transferred : RawEntry witness split 69241 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69241 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69241+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69241 frame ∧
      Highway (fun i => orbit v (69241+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order333
