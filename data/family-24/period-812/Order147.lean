import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder147 126 0xa00b00000000100200300000000000000100200300400500600700800900a00b00000100200300400500600700800900000000000000000100200000100000000000100200300000000000100200300400000100200000100000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 4949
#last_grid gridOrder147 runOrder147

namespace Order147
def rule := Lift.literal 125 [9, 20, 31, 42, 53, 64, 66, 68, 71, 76, 77, 78, 82, 83, 84, 86, 89, 90, 91, 92, 93, 103, 115, 116, 117, 118, 122, 123]
def split : Second.Split 9 := ⟨5,1,2,1,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,35),.west⟩
def schedule := 0xa00b00000000100200300000000000000100200300400500600700800900a00b00000100200300400500600700800900000000000000000100200000100000000000100200300000000000100200300400000100200000100000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[9, 20, 31, 42, 53, 64, 66, 68, 71, 76, 77, 78, 82, 83, 84, 86, 89, 90, 91, 92, 93, 103, 115, 116, 117, 118, 122, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=125) (rs:=[9, 20, 31, 42, 53, 64, 66, 68, 71, 76, 77, 78, 82, 83, 84, 86, 89, 90, 91, 92, 93, 103, 115, 116, 117, 118, 122, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 4949 (start 20) gridOrder147 := runOrder147

theorem grid : Lift.gate 126 15 20 frame split 45386
    (Carrier.stop 126 schedule gridOrder147) = true := by decide +kernel

theorem entered : Lift.Entry rule 45386 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-9,37,48⟩ 125 20 45386
    (Carrier.stop 126 schedule gridOrder147) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45386 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45386 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 123 [9, 20, 31, 42, 53, 64, 66, 68, 71, 76, 77, 78, 82, 83, 84, 86, 89, 90, 91, 92, 93, 103, 115, 116, 117, 118, 122, 123]

theorem transferred : RawEntry witness split 45386 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45386 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45386 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45386) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45386+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=45386) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45386 frame ∧
      Highway (fun i => orbit v (45386+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order147
