import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x090 223 0xd00000100000100000100200000100200300000000000000100000100000000000000000000000000000100200000100000000100000100200000000100000100200000000100000100200000000100200000100200300400500600000100200000100200300000100200300000000000000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 16668
#last_grid gridRef14x090 runRef14x090

namespace Ref14x090
def rule := Lift.literal 222 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 149, 150, 154, 158, 161, 168, 171, 172, 175, 177, 178, 181, 183, 184, 187, 189, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 207, 208, 209, 210, 214, 217, 219, 221]
def split : Second.Split 12 := ⟨0,6,12,9,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0xd00000100000100000100200000100200300000000000000100000100000000000000000000000000000100200000100000000100000100200000000100000100200000000100000100200000000100200000100200300400500600000100200000100200300000100200300000000000000100000100200000000100200000000000000000100000100200300400500000000000000100000000000000000100200300400500600000000000000000100200000000100200000000100000000100200300400500600000000000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 149, 150, 154, 158, 161, 168, 171, 172, 175, 177, 178, 181, 183, 184, 187, 189, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 207, 208, 209, 210, 214, 217, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=222) (rs:=[12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 149, 150, 154, 158, 161, 168, 171, 172, 175, 177, 178, 181, 183, 184, 187, 189, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 207, 208, 209, 210, 214, 217, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 16668 (start 24) gridRef14x090 := runRef14x090

theorem grid : Lift.gate 223 25 24 frame split 109832
    (Carrier.stop 223 schedule gridRef14x090) = true := by decide +kernel

theorem entered : Lift.Entry rule 109832 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-21,52,55⟩ 222 24 109832
    (Carrier.stop 223 schedule gridRef14x090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109832 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109832 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 81, 84, 86, 87, 88, 95, 96, 98, 99, 102, 103, 106, 107, 108, 109, 110, 117, 118, 119, 120, 121, 123, 124, 125, 126, 132, 134, 135, 136, 137, 138, 141, 142, 145, 147, 148, 149, 150, 154, 158, 161, 168, 171, 172, 175, 177, 178, 181, 183, 184, 187, 189, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 203, 205, 207, 208, 209, 210, 214, 217, 219, 221]

theorem transferred : RawEntry witness split 109832 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109832 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109832 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=109832) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109832+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=109832) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109832 frame ∧
      Highway (fun i => orbit v (109832+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x090
