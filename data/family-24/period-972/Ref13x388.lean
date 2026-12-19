import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x388 240 0xc00d00e00f01001100000100200300000100000100000000100200300000000000000100200300400000100200300400500000100200000100200300000100200000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 12248
#last_grid gridRef13x388 runRef13x388

namespace Ref13x388
def rule := Lift.literal 239 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 212, 217, 218, 219, 220, 224, 225, 227, 229, 233]
def split : Second.Split 11 := ⟨5,7,7,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00f01001100000100200300000100000100000000100200300000000000000100200300400000100200300400500000100200000100200300000100200000000100200300400500000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 212, 217, 218, 219, 220, 224, 225, 227, 229, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 212, 217, 218, 219, 220, 224, 225, 227, 229, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 12248 (start 20) gridRef13x388 := runRef13x388

theorem grid : Lift.gate 240 13 20 frame split 63233
    (Carrier.stop 240 schedule gridRef13x388) = true := by decide +kernel

theorem entered : Lift.Entry rule 63233 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,41,33⟩ 239 20 63233
    (Carrier.stop 240 schedule gridRef13x388) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63233 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63233 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 195, 196, 199, 203, 206, 212, 217, 218, 219, 220, 224, 225, 227, 229, 233]

theorem transferred : RawEntry witness split 63233 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63233 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63233 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63233) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63233+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63233) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63233 frame ∧
      Highway (fun i => orbit v (63233+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x388
