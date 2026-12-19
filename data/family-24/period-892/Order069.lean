import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder069 117 0xb00c00d00e00000000100000100000000000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3303
#last_grid gridOrder069 runOrder069

namespace Order069
def rule := Lift.literal 116 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 106, 107, 109, 111, 112]
def split : Second.Split 10 := ⟨7,2,7,0,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-10),.east⟩
def schedule := 0xb00c00d00e00000000100000100000000000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 117 schedule :=
  Lift.checked (k:=116) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 106, 107, 109, 111, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=116) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 106, 107, 109, 111, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 117 schedule 3303 (start 16) gridOrder069 := runOrder069

theorem grid : Lift.gate 117 16 16 frame split 32980
    (Carrier.stop 117 schedule gridOrder069) = true := by decide +kernel

theorem entered : Lift.Entry rule 32980 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-14,36,33⟩ 116 16 32980
    (Carrier.stop 117 schedule gridOrder069) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32980 ≤ 116 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32980 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 106, 107, 109, 111, 112]

theorem transferred : RawEntry witness split 32980 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32980 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32980 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32980) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32980+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32980) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 116 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32980 frame ∧
      Highway (fun i => orbit v (32980+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=116) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order069
