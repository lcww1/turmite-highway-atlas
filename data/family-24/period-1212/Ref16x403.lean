import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x403 174 0xf00000100200300400000000100000100200000000000100000100200000100200300400500000000000000000000100200000100000000000000000100000000000100200000100200300000000000100000000100200300400500600000000100200000100200000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 2672
#last_grid gridRef16x403 runRef16x403

namespace Ref16x403
def rule := Lift.literal 173 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 107, 110, 111, 118, 119, 121, 122, 123, 127, 130, 131, 132, 134, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 154, 157, 159, 160, 161, 164, 166, 167, 172]
def split : Second.Split 14 := ⟨2,0,13,9,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,17),.north⟩
def schedule := 0xf00000100200300400000000100000100200000000000100000100200000100200300400500000000000000000000100200000100000000000000000100000000000100200000100200300000000000100000000100200300400500600000000100200000100200000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 107, 110, 111, 118, 119, 121, 122, 123, 127, 130, 131, 132, 134, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 154, 157, 159, 160, 161, 164, 166, 167, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=173) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 107, 110, 111, 118, 119, 121, 122, 123, 127, 130, 131, 132, 134, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 154, 157, 159, 160, 161, 164, 166, 167, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 2672 (start 20) gridRef16x403 := runRef16x403

theorem grid : Lift.gate 174 13 20 frame split 36807
    (Carrier.stop 174 schedule gridRef16x403) = true := by decide +kernel

theorem entered : Lift.Entry rule 36807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,28,34⟩ 173 20 36807
    (Carrier.stop 174 schedule gridRef16x403) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36807 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36807 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 107, 110, 111, 118, 119, 121, 122, 123, 127, 130, 131, 132, 134, 135, 136, 137, 138, 140, 143, 144, 145, 146, 147, 148, 154, 157, 159, 160, 161, 164, 166, 167, 172]

theorem transferred : RawEntry witness split 36807 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36807 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36807 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36807) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36807+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36807) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36807 frame ∧
      Highway (fun i => orbit v (36807+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x403
