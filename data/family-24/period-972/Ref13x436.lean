import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x436 195 0xc00d00000000100000100000100000100200000000100000000100200000100200000100000100000000000000100200300000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 8390
#last_grid gridRef13x436 runRef13x436

namespace Ref13x436
def rule := Lift.literal 194 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 182, 185, 187, 189, 191, 192]
def split : Second.Split 11 := ⟨5,3,7,3,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00000000100000100000100000100200000000100000000100200000100200000100000100000000000000100200300000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 182, 185, 187, 189, 191, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=194) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 182, 185, 187, 189, 191, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 8390 (start 17) gridRef13x436 := runRef13x436

theorem grid : Lift.gate 195 13 17 frame split 52741
    (Carrier.stop 195 schedule gridRef13x436) = true := by decide +kernel

theorem entered : Lift.Entry rule 52741 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,36,34⟩ 194 17 52741
    (Carrier.stop 195 schedule gridRef13x436) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52741 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52741 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 182, 185, 187, 189, 191, 192]

theorem transferred : RawEntry witness split 52741 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52741 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52741 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=52741) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52741+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=52741) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52741 frame ∧
      Highway (fun i => orbit v (52741+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x436
