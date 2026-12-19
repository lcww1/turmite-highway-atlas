import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder056 173 0xb00000000000000000000000100200300400000000000000000100200300400000100000000100200000100000000000100000100200000100000000000000000000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2549
#last_grid gridOrder056 runOrder056

namespace Order056
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 126, 129, 130, 131, 132, 133, 134, 136, 139, 141, 142, 143, 145, 148, 149, 151, 156, 157, 158, 159, 160, 165, 166, 167, 168, 169, 170, 171]
def split : Second.Split 10 := ⟨7,3,9,0,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xb00000000000000000000000100200300400000000000000000100200300400000100000000100200000100000000000100000100200000100000000000000000000100200000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 126, 129, 130, 131, 132, 133, 134, 136, 139, 141, 142, 143, 145, 148, 149, 151, 156, 157, 158, 159, 160, 165, 166, 167, 168, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 126, 129, 130, 131, 132, 133, 134, 136, 139, 141, 142, 143, 145, 148, 149, 151, 156, 157, 158, 159, 160, 165, 166, 167, 168, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 2549 (start 12) gridOrder056 := runOrder056

theorem grid : Lift.gate 173 21 12 frame split 24744
    (Carrier.stop 173 schedule gridOrder056) = true := by decide +kernel

theorem entered : Lift.Entry rule 24744 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,30,29⟩ 172 12 24744
    (Carrier.stop 173 schedule gridOrder056) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24744 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24744 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 122, 124, 126, 129, 130, 131, 132, 133, 134, 136, 139, 141, 142, 143, 145, 148, 149, 151, 156, 157, 158, 159, 160, 165, 166, 167, 168, 169, 170, 171]

theorem transferred : RawEntry witness split 24744 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24744 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24744 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24744) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24744+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24744) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24744 frame ∧
      Highway (fun i => orbit v (24744+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order056
