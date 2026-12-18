import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder119 130 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200000100200000100200300000100000000000100000100200300400500600700800900000100200000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 3417
#last_grid gridOrder119 runOrder119

namespace Order119
def rule := Lift.literal 129 [9, 20, 31, 42, 53, 63, 64, 67, 77, 79, 80, 81, 83, 87, 90, 93, 103, 114, 125]
def split : Second.Split 9 := ⟨1,3,9,5,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,11),.west⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100200000100200000100200300000100000000000100000100200300400500600700800900000100200000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 67, 77, 79, 80, 81, 83, 87, 90, 93, 103, 114, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 67, 77, 79, 80, 81, 83, 87, 90, 93, 103, 114, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3417 (start 15) gridOrder119 := runOrder119

theorem grid : Lift.gate 130 14 15 frame split 34018
    (Carrier.stop 130 schedule gridOrder119) = true := by decide +kernel

theorem entered : Lift.Entry rule 34018 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-24,31,38⟩ 129 15 34018
    (Carrier.stop 130 schedule gridOrder119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34018 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34018 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 67, 77, 79, 80, 81, 83, 87, 90, 93]

theorem transferred : RawEntry witness split 34018 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34018 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34018 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34018) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34018+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34018) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34018 frame ∧
      Highway (fun i => orbit v (34018+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order119
