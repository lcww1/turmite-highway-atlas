import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder167 130 0xa00000000100200000000000000000000000000100000000100200000000000000100000100000000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 3328
#last_grid gridOrder167 runOrder167

namespace Order167
def rule := Lift.literal 129 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 104, 106, 108, 109, 110, 111, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128]
def split : Second.Split 9 := ⟨2,0,7,4,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-14),.south⟩
def schedule := 0xa00000000100200000000000000000000000000100000000100200000000000000100000100000000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 104, 106, 108, 109, 110, 111, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=129) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 104, 106, 108, 109, 110, 111, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3328 (start 20) gridOrder167 := runOrder167

theorem grid : Lift.gate 130 13 20 frame split 26085
    (Carrier.stop 130 schedule gridOrder167) = true := by decide +kernel

theorem entered : Lift.Entry rule 26085 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,27,32⟩ 129 20 26085
    (Carrier.stop 130 schedule gridOrder167) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26085 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26085 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 104, 106, 108, 109, 110, 111, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128]

theorem transferred : RawEntry witness split 26085 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26085 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26085 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26085) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26085+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26085) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26085 frame ∧
      Highway (fun i => orbit v (26085+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order167
