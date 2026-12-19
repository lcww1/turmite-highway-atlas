import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x400 197 0xc00000000000100000100200300400000000100200300000100000000100200000100200000100000100000000000000100200300000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 7934
#last_grid gridRef13x400 runRef13x400

namespace Ref13x400
def rule := Lift.literal 196 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 185, 186, 191, 193, 194, 195]
def split : Second.Split 11 := ⟨5,6,7,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000000000100000100200300400000000100200300000100000000100200000100200000100000100000000000000100200300000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 185, 186, 191, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 185, 186, 191, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 7934 (start 17) gridRef13x400 := runRef13x400

theorem grid : Lift.gate 197 13 17 frame split 51669
    (Carrier.stop 197 schedule gridRef13x400) = true := by decide +kernel

theorem entered : Lift.Entry rule 51669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,36,34⟩ 196 17 51669
    (Carrier.stop 197 schedule gridRef13x400) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51669 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 165, 166, 167, 168, 170, 172, 175, 178, 179, 181, 185, 186, 191, 193, 194, 195]

theorem transferred : RawEntry witness split 51669 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51669 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51669+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51669) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51669 frame ∧
      Highway (fun i => orbit v (51669+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x400
