import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x342 232 0xc00d00e00f00000000100200300400000000000100000100200300400000100000000100000100200300400500600700000000000100200300000100000100200000100200000000000100200000100200000000100000000000000000000100200300000100000100200300000000000100000000000000000100000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 14768
#last_grid gridRef13x342 runRef13x342

namespace Ref13x342
def rule := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 163, 165, 169, 170, 171, 172, 173, 174, 176, 177, 180, 183, 184, 185, 188, 191, 193, 197, 198, 199, 207, 209, 210, 212, 217, 219, 220, 221, 226, 227]
def split : Second.Split 11 := ⟨2,8,6,6,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00f00000000100200300400000000000100000100200300400000100000000100000100200300400500600700000000000100200300000100000100200000100200000000000100200000100200000000100000000000000000000100200300000100000100200300000000000100000000000000000100000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 163, 165, 169, 170, 171, 172, 173, 174, 176, 177, 180, 183, 184, 185, 188, 191, 193, 197, 198, 199, 207, 209, 210, 212, 217, 219, 220, 221, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 163, 165, 169, 170, 171, 172, 173, 174, 176, 177, 180, 183, 184, 185, 188, 191, 193, 197, 198, 199, 207, 209, 210, 212, 217, 219, 220, 221, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 14768 (start 21) gridRef13x342 := runRef13x342

theorem grid : Lift.gate 232 13 21 frame split 79645
    (Carrier.stop 232 schedule gridRef13x342) = true := by decide +kernel

theorem entered : Lift.Entry rule 79645 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,42,39⟩ 231 21 79645
    (Carrier.stop 232 schedule gridRef13x342) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79645 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79645 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 151, 152, 153, 154, 155, 157, 158, 159, 163, 165, 169, 170, 171, 172, 173, 174, 176, 177, 180, 183, 184, 185, 188, 191, 193, 197, 198, 199, 207, 209, 210, 212, 217, 219, 220, 221, 226, 227]

theorem transferred : RawEntry witness split 79645 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79645 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79645 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=79645) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79645+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=79645) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79645 frame ∧
      Highway (fun i => orbit v (79645+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x342
