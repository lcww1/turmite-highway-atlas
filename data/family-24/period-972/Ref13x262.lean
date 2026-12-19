import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x262 187 0xc00d00000000000100000100000000000000100000100200000100000000000100000100000000100000100200300400500000000100000100000100200000100000100200300000000000100000000100200000100200000100000100000000100200300400500000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3388
#last_grid gridRef13x262 runRef13x262

namespace Ref13x262
def rule := Lift.literal 186 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 124, 126, 128, 131, 134, 135, 137, 138, 139, 143, 145, 148, 150, 152, 153, 159, 161, 162, 164, 166, 167, 168, 170, 173, 175, 176, 177, 178, 180, 182, 183, 184]
def split : Second.Split 11 := ⟨6,8,1,2,1,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xc00d00000000000100000100000000000000100000100200000100000000000100000100000000100000100200300400500000000100000100000100200000100000100200300000000000100000000100200000100200000100000100000000100200300400500000100200300400500600700800900a00b00c00d00000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 124, 126, 128, 131, 134, 135, 137, 138, 139, 143, 145, 148, 150, 152, 153, 159, 161, 162, 164, 166, 167, 168, 170, 173, 175, 176, 177, 178, 180, 182, 183, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=186) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 124, 126, 128, 131, 134, 135, 137, 138, 139, 143, 145, 148, 150, 152, 153, 159, 161, 162, 164, 166, 167, 168, 170, 173, 175, 176, 177, 178, 180, 182, 183, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3388 (start 17) gridRef13x262 := runRef13x262

theorem grid : Lift.gate 187 23 17 frame split 34170
    (Carrier.stop 187 schedule gridRef13x262) = true := by decide +kernel

theorem entered : Lift.Entry rule 34170 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,37,35⟩ 186 17 34170
    (Carrier.stop 187 schedule gridRef13x262) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34170 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34170 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 98, 103, 117, 123, 124, 126, 128, 131, 134, 135, 137, 138, 139, 143, 145, 148, 150, 152, 153, 159, 161, 162, 164, 166, 167, 168, 170, 173, 175, 176, 177, 178, 180, 182, 183, 184]

theorem transferred : RawEntry witness split 34170 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34170 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34170 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34170) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34170+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34170) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34170 frame ∧
      Highway (fun i => orbit v (34170+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x262
