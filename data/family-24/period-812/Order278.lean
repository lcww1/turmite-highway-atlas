import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder278 149 0xa00b00c00000100200300400000000100200300400500600700000000000100000100200300000100200300000100200000000000000000100000100000100000100000000100200300000100200000100200000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 3857
#last_grid gridOrder278 runOrder278

namespace Order278
def rule := Lift.literal 148 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 96, 99, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 119, 123, 127, 129, 130, 131, 139, 140, 145]
def split : Second.Split 9 := ⟨3,4,1,3,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00c00000100200300400000000100200300400500600700000000000100000100200300000100200300000100200000000000000000100000100000100000100000000100200300000100200000100200000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 96, 99, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 119, 123, 127, 129, 130, 131, 139, 140, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=148) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 96, 99, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 119, 123, 127, 129, 130, 131, 139, 140, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 3857 (start 16) gridOrder278 := runOrder278

theorem grid : Lift.gate 149 13 16 frame split 24663
    (Carrier.stop 149 schedule gridOrder278) = true := by decide +kernel

theorem entered : Lift.Entry rule 24663 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,29,28⟩ 148 16 24663
    (Carrier.stop 149 schedule gridOrder278) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24663 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24663 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 96, 99, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 119, 123, 127, 129, 130, 131, 139, 140, 145]

theorem transferred : RawEntry witness split 24663 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24663 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24663 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24663) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24663+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24663) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24663 frame ∧
      Highway (fun i => orbit v (24663+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order278
