import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder301 174 0xb00000000000100000000000000100000100000100200000100000000000000100000100200300000100200300000100000000100000000000000000100200000000100000000000000100200000100200300000100000000000000100000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 9905
#last_grid gridOrder301 runOrder301

namespace Order301
def rule := Lift.literal 173 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 113, 114, 115, 116, 118, 122, 125, 126, 127, 128, 130, 131, 134, 135, 136, 137, 138, 140, 141, 143, 147, 151, 153, 154, 155, 156, 158, 161, 163, 165, 166, 167, 168, 170, 171, 172]
def split : Second.Split 10 := ⟨3,0,4,4,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xb00000000000100000000000000100000100000100200000100000000000000100000100200300000100200300000100000000100000000000000000100200000000100000000000000100200000100200300000100000000000000100000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 113, 114, 115, 116, 118, 122, 125, 126, 127, 128, 130, 131, 134, 135, 136, 137, 138, 140, 141, 143, 147, 151, 153, 154, 155, 156, 158, 161, 163, 165, 166, 167, 168, 170, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 113, 114, 115, 116, 118, 122, 125, 126, 127, 128, 130, 131, 134, 135, 136, 137, 138, 140, 141, 143, 147, 151, 153, 154, 155, 156, 158, 161, 163, 165, 166, 167, 168, 170, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 9905 (start 27) gridOrder301 := runOrder301

theorem grid : Lift.gate 174 13 27 frame split 61903
    (Carrier.stop 174 schedule gridOrder301) = true := by decide +kernel

theorem entered : Lift.Entry rule 61903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-18,46,48⟩ 173 27 61903
    (Carrier.stop 174 schedule gridOrder301) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61903 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 113, 114, 115, 116, 118, 122, 125, 126, 127, 128, 130, 131, 134, 135, 136, 137, 138, 140, 141, 143, 147, 151, 153, 154, 155, 156, 158, 161, 163, 165, 166, 167, 168, 170, 171, 172]

theorem transferred : RawEntry witness split 61903 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61903 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61903+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61903) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61903 frame ∧
      Highway (fun i => orbit v (61903+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order301
