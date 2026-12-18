import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder074 154 0xa00000000000000100000100200000100200300400500600000100200300000000000000100000000000100000100000000000100200300400000000100200000000100000000000000000000100000100200000000100000100000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 3677
#last_grid gridOrder074 runOrder074

namespace Order074
def rule := Lift.literal 153 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 110, 111, 114, 115, 120, 121, 122, 124, 126, 127, 128, 130, 131, 132, 133, 137, 144, 147, 149, 150, 151, 152]
def split : Second.Split 9 := ⟨0,7,4,6,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00000000000000100000100200000100200300400500600000100200300000000000000100000000000100000100000000000100200300400000000100200000000100000000000000000000100000100200000000100000100000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 110, 111, 114, 115, 120, 121, 122, 124, 126, 127, 128, 130, 131, 132, 133, 137, 144, 147, 149, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=153) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 110, 111, 114, 115, 120, 121, 122, 124, 126, 127, 128, 130, 131, 132, 133, 137, 144, 147, 149, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 3677 (start 13) gridOrder074 := runOrder074

theorem grid : Lift.gate 154 13 13 frame split 24419
    (Carrier.stop 154 schedule gridOrder074) = true := by decide +kernel

theorem entered : Lift.Entry rule 24419 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,28,30⟩ 153 13 24419
    (Carrier.stop 154 schedule gridOrder074) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24419 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24419 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 110, 111, 114, 115, 120, 121, 122, 124, 126, 127, 128, 130, 131, 132, 133, 137, 144, 147, 149, 150, 151, 152]

theorem transferred : RawEntry witness split 24419 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24419 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24419 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24419) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24419+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24419) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24419 frame ∧
      Highway (fun i => orbit v (24419+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order074
