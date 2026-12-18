import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder221 147 0xa00b00c00000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 4621
#last_grid gridOrder221 runOrder221

namespace Order221
def rule := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 136, 141, 143]
def split : Second.Split 9 := ⟨4,1,8,2,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00b00c00000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000100000000000100000100000100000000000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 136, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 136, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 4621 (start 22) gridOrder221 := runOrder221

theorem grid : Lift.gate 147 29 22 frame split 37532
    (Carrier.stop 147 schedule gridOrder221) = true := by decide +kernel

theorem entered : Lift.Entry rule 37532 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-23,38,36⟩ 146 22 37532
    (Carrier.stop 147 schedule gridOrder221) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37532 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37532 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 77, 78, 80, 82, 84, 85, 86, 88, 89, 103, 114, 125, 136, 141, 143]

theorem transferred : RawEntry witness split 37532 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37532 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37532 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37532) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37532+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37532) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37532 frame ∧
      Highway (fun i => orbit v (37532+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order221
