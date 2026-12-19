import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x197 178 0xe00000000000000000100000100000100000100000100000000100000000100200000000100000000100000000000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 3994
#last_grid gridRef15x197 runRef15x197

namespace Ref15x197
def rule := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 151, 152, 154, 155, 158, 159, 161, 162, 164, 166, 168, 170, 172, 173, 174, 175, 176]
def split : Second.Split 13 := ⟨9,9,12,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00000000000000000100000100000100000100000100000000100000000100200000000100000000100000000000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 151, 152, 154, 155, 158, 159, 161, 162, 164, 166, 168, 170, 172, 173, 174, 175, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 151, 152, 154, 155, 158, 159, 161, 162, 164, 166, 168, 170, 172, 173, 174, 175, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 3994 (start 13) gridRef15x197 := runRef15x197

theorem grid : Lift.gate 178 24 13 frame split 38478
    (Carrier.stop 178 schedule gridRef15x197) = true := by decide +kernel

theorem entered : Lift.Entry rule 38478 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,32,34⟩ 177 13 38478
    (Carrier.stop 178 schedule gridRef15x197) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38478 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38478 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 151, 152, 154, 155, 158, 159, 161, 162, 164, 166, 168, 170, 172, 173, 174, 175, 176]

theorem transferred : RawEntry witness split 38478 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38478 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38478 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38478) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38478+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38478) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38478 frame ∧
      Highway (fun i => orbit v (38478+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x197
