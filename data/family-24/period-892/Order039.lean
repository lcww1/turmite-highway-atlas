import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder039 133 0xb00c00000100200000000000000000000100000100000000100000100200300000000100000100000000000100200300400500600000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3226
#last_grid gridOrder039 runOrder039

namespace Order039
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 104, 105, 106, 108, 110, 111, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 130]
def split : Second.Split 10 := ⟨0,3,6,7,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00000100200000000000000000000100000100000000100000100200300000000100000100000000000100200300400500600000000100200000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 104, 105, 106, 108, 110, 111, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 104, 105, 106, 108, 110, 111, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 3226 (start 21) gridOrder039 := runOrder039

theorem grid : Lift.gate 133 13 21 frame split 27245
    (Carrier.stop 133 schedule gridOrder039) = true := by decide +kernel

theorem entered : Lift.Entry rule 27245 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,34,32⟩ 132 21 27245
    (Carrier.stop 133 schedule gridOrder039) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27245 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27245 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 96, 97, 104, 105, 106, 108, 110, 111, 115, 117, 118, 120, 122, 123, 124, 125, 126, 127, 130]

theorem transferred : RawEntry witness split 27245 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27245 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27245 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27245) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27245+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27245) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27245 frame ∧
      Highway (fun i => orbit v (27245+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order039
