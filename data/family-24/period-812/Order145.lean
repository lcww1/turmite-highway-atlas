import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder145 130 0xa00000000000100200300400500600000100200300400000000000100000000000000000100200300000000100200300000100200300000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 3075
#last_grid gridOrder145 runOrder145

namespace Order145
def rule := Lift.literal 129 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 110, 112, 113, 114, 119, 126, 127, 128]
def split : Second.Split 9 := ⟨5,1,4,1,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000000000100200300400500600000100200300400000000000100000000000000000100200300000000100200300000100200300000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 110, 112, 113, 114, 119, 126, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 110, 112, 113, 114, 119, 126, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 3075 (start 15) gridOrder145 := runOrder145

theorem grid : Lift.gate 130 14 15 frame split 22207
    (Carrier.stop 130 schedule gridOrder145) = true := by decide +kernel

theorem entered : Lift.Entry rule 22207 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,29,28⟩ 129 15 22207
    (Carrier.stop 130 schedule gridOrder145) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22207 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22207 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 97, 101, 102, 106, 107, 108, 109, 110, 112, 113, 114, 119, 126, 127, 128]

theorem transferred : RawEntry witness split 22207 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22207 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22207 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22207) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22207+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22207) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22207 frame ∧
      Highway (fun i => orbit v (22207+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order145
