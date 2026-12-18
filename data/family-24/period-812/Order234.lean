import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder234 155 0xa00000000100200300000100000000100200000100200000100200300400000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 4865
#last_grid gridOrder234 runOrder234

namespace Order234
def rule := Lift.literal 154 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 148, 152, 153]
def split : Second.Split 9 := ⟨2,7,4,4,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000000100200300000100000000100200000100200000100200300400000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 148, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=154) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 148, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 4865 (start 25) gridOrder234 := runOrder234

theorem grid : Lift.gate 155 13 25 frame split 37319
    (Carrier.stop 155 schedule gridOrder234) = true := by decide +kernel

theorem entered : Lift.Entry rule 37319 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,37,34⟩ 154 25 37319
    (Carrier.stop 155 schedule gridOrder234) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37319 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37319 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 148, 152, 153]

theorem transferred : RawEntry witness split 37319 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37319 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37319 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37319) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37319+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37319) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37319 frame ∧
      Highway (fun i => orbit v (37319+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order234
