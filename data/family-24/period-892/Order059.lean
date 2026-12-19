import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder059 130 0xb00c00d00e00000000100000100000100200300400000000000000100200000000100000000000000000100200000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3225
#last_grid gridOrder059 runOrder059

namespace Order059
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 112, 113, 114, 115, 120, 122, 124, 125]
def split : Second.Split 10 := ⟨0,5,4,7,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xb00c00d00e00000000100000100000100200300400000000000000100200000000100000000000000000100200000000000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 112, 113, 114, 115, 120, 122, 124, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 112, 113, 114, 115, 120, 122, 124, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3225 (start 21) gridOrder059 := runOrder059

theorem grid : Lift.gate 130 13 21 frame split 26415
    (Carrier.stop 130 schedule gridOrder059) = true := by decide +kernel

theorem entered : Lift.Entry rule 26415 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,31,32⟩ 129 21 26415
    (Carrier.stop 130 schedule gridOrder059) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26415 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26415 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 112, 113, 114, 115, 120, 122, 124, 125]

theorem transferred : RawEntry witness split 26415 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26415 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26415 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26415) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26415+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26415) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26415 frame ∧
      Highway (fun i => orbit v (26415+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order059
