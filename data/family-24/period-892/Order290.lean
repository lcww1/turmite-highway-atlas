import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder290 154 0xb00c00d00000100000100000100200000000000100000100200300400000000100000100000000100200300400000000100200300400000000000000000100200300400500000100200000000000100000000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5311
#last_grid gridOrder290 runOrder290

namespace Order290
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 113, 114, 115, 116, 117, 122, 123, 128, 129, 131, 133, 134, 139, 141, 142, 143, 146, 148, 150]
def split : Second.Split 10 := ⟨2,8,4,5,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000100000100000100200000000000100000100200300400000000100000100000000100200300400000000100200300400000000000000000100200300400500000100200000000000100000000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 113, 114, 115, 116, 117, 122, 123, 128, 129, 131, 133, 134, 139, 141, 142, 143, 146, 148, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 113, 114, 115, 116, 117, 122, 123, 128, 129, 131, 133, 134, 139, 141, 142, 143, 146, 148, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 5311 (start 21) gridOrder290 := runOrder290

theorem grid : Lift.gate 154 14 21 frame split 36907
    (Carrier.stop 154 schedule gridOrder290) = true := by decide +kernel

theorem entered : Lift.Entry rule 36907 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,34,35⟩ 153 21 36907
    (Carrier.stop 154 schedule gridOrder290) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36907 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36907 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 100, 102, 103, 104, 107, 113, 114, 115, 116, 117, 122, 123, 128, 129, 131, 133, 134, 139, 141, 142, 143, 146, 148, 150]

theorem transferred : RawEntry witness split 36907 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36907 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36907 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36907) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36907+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36907) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36907 frame ∧
      Highway (fun i => orbit v (36907+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order290
