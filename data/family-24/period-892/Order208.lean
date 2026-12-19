import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder208 136 0xb00c00d00e00000000000100000000100000000100200300400000100200300400500600700000100200300400500600700800900a00000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2083
#last_grid gridOrder208 runOrder208

namespace Order208
def rule := Lift.literal 135 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 118, 123, 124, 126, 127, 129, 130, 131]
def split : Second.Split 10 := ⟨2,0,10,5,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00e00000000000100000000100000000100200300400000100200300400500600700000100200300400500600700800900a00000100200000100000000000000100200300400000100200300000100000000100200300400500600000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 118, 123, 124, 126, 127, 129, 130, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 118, 123, 124, 126, 127, 129, 130, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 2083 (start 11) gridOrder208 := runOrder208

theorem grid : Lift.gate 136 13 11 frame split 21183
    (Carrier.stop 136 schedule gridOrder208) = true := by decide +kernel

theorem entered : Lift.Entry rule 21183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,24,33⟩ 135 11 21183
    (Carrier.stop 136 schedule gridOrder208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21183 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21183 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 72, 79, 80, 82, 86, 91, 92, 93, 94, 96, 99, 110, 118, 123, 124, 126, 127, 129, 130, 131]

theorem transferred : RawEntry witness split 21183 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21183 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21183 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21183) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21183+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21183) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21183 frame ∧
      Highway (fun i => orbit v (21183+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order208
