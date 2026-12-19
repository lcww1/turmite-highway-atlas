import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder296 147 0xb00c00000000100200000000000100000100000000100200000100200300000100000000000100200000100000000000100200300400000100200300400500600700800900a00b00000000100200300000000100200300400000100000100000000100200300000000100200300400500000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1553
#last_grid gridOrder296 runOrder296

namespace Order296
def rule := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 117, 119, 122, 123, 124, 126, 130, 133, 134, 136, 138, 139, 140, 143, 144]
def split : Second.Split 10 := ⟨2,8,10,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000000100200000000000100000100000000100200000100200300000100000000000100200000100000000000100200300400000100200300400500600700800900a00b00000000100200300000000100200300400000100000100000000100200300000000100200300400500000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 117, 119, 122, 123, 124, 126, 130, 133, 134, 136, 138, 139, 140, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 117, 119, 122, 123, 124, 126, 130, 133, 134, 136, 138, 139, 140, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 1553 (start 11) gridOrder296 := runOrder296

theorem grid : Lift.gate 147 13 11 frame split 15671
    (Carrier.stop 147 schedule gridOrder296) = true := by decide +kernel

theorem entered : Lift.Entry rule 15671 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,24,24⟩ 146 11 15671
    (Carrier.stop 147 schedule gridOrder296) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15671 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15671 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 117, 119, 122, 123, 124, 126, 130, 133, 134, 136, 138, 139, 140, 143, 144]

theorem transferred : RawEntry witness split 15671 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15671 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15671 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15671) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15671+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15671) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15671 frame ∧
      Highway (fun i => orbit v (15671+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order296
