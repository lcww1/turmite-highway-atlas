import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder042 156 0xb00c00d00e00000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000100000100000000000100000100200300400500600700800900a00000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 29 "" 16384 6817
#last_grid gridOrder042 runOrder042

namespace Order042
def rule := Lift.literal 155 [10, 22, 34, 46, 58, 71, 73, 74, 85, 87, 88, 89, 91, 93, 97, 110, 122, 134, 146, 148, 149, 150, 151]
def split : Second.Split 10 := ⟨0,3,9,7,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-11),.south⟩
def schedule := 0xb00c00d00e00000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300000100000100000000000100000100200300400500600700800900a00000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 85, 87, 88, 89, 91, 93, 97, 110, 122, 134, 146, 148, 149, 150, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=155) (rs:=[10, 22, 34, 46, 58, 71, 73, 74, 85, 87, 88, 89, 91, 93, 97, 110, 122, 134, 146, 148, 149, 150, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 6817 (start 29) gridOrder042 := runOrder042

theorem grid : Lift.gate 156 22 29 frame split 69971
    (Carrier.stop 156 schedule gridOrder042) = true := by decide +kernel

theorem entered : Lift.Entry rule 69971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-21,44,43⟩ 155 29 69971
    (Carrier.stop 156 schedule gridOrder042) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69971 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [10, 22, 34, 46, 58, 71, 73, 74, 85, 87, 88, 89, 91, 93, 97, 110, 122, 134, 146, 148, 149, 150, 151]

theorem transferred : RawEntry witness split 69971 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69971 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69971+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=69971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69971 frame ∧
      Highway (fun i => orbit v (69971+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order042
