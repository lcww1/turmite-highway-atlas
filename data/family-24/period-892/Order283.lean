import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder283 173 0xb00c00d00e00000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100200000100000000000100200000100000100000100200000000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 46 "" 16384 8146
#last_grid gridOrder283 runOrder283

namespace Order283
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 72, 74, 76, 77, 78, 79, 82, 84, 86, 89, 90, 91, 93, 96, 110, 122, 134, 146, 158, 168]
def split : Second.Split 10 := ⟨5,1,2,2,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,-6),.south⟩
def schedule := 0xb00c00d00e00000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000100200000100000000000100200000100000100000100200000000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 72, 74, 76, 77, 78, 79, 82, 84, 86, 89, 90, 91, 93, 96, 110, 122, 134, 146, 158, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 72, 74, 76, 77, 78, 79, 82, 84, 86, 89, 90, 91, 93, 96, 110, 122, 134, 146, 158, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 8146 (start 46) gridOrder283 := runOrder283

theorem grid : Lift.gate 173 20 46 frame split 70361
    (Carrier.stop 173 schedule gridOrder283) = true := by decide +kernel

theorem entered : Lift.Entry rule 70361 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-42,-14,57,37⟩ 172 46 70361
    (Carrier.stop 173 schedule gridOrder283) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70361 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70361 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 72, 74, 76, 77, 78, 79, 82, 84, 86, 89, 90, 91, 93, 96, 110, 122, 134, 146, 158, 168]

theorem transferred : RawEntry witness split 70361 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70361 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70361 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70361) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70361+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=70361) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70361 frame ∧
      Highway (fun i => orbit v (70361+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order283
