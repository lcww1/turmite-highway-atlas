import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder276 132 0xb00000000100000000100000100000100200300400500000000000000000100000100000000100000100200000100200300000100000100200000100200300400500000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1927
#last_grid gridOrder276 runOrder276

namespace Order276
def rule := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 93, 96, 98, 102, 105, 107, 108, 110, 112, 113, 114, 115, 116, 122, 124, 126, 127, 129, 130]
def split : Second.Split 10 := ⟨2,7,1,5,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000000100000000100000100000100200300400500000000000000000100000100000000100000100200000100200300000100000100200000100200300400500000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 93, 96, 98, 102, 105, 107, 108, 110, 112, 113, 114, 115, 116, 122, 124, 126, 127, 129, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 93, 96, 98, 102, 105, 107, 108, 110, 112, 113, 114, 115, 116, 122, 124, 126, 127, 129, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 1927 (start 12) gridOrder276 := runOrder276

theorem grid : Lift.gate 132 13 12 frame split 19455
    (Carrier.stop 132 schedule gridOrder276) = true := by decide +kernel

theorem entered : Lift.Entry rule 19455 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,23,29⟩ 131 12 19455
    (Carrier.stop 132 schedule gridOrder276) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19455 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19455 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 93, 96, 98, 102, 105, 107, 108, 110, 112, 113, 114, 115, 116, 122, 124, 126, 127, 129, 130]

theorem transferred : RawEntry witness split 19455 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19455 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19455 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19455) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19455+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19455) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19455 frame ∧
      Highway (fun i => orbit v (19455+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order276
