import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x792 247 0xf00000000100200000000100000100000100200300400500000100000100200300400500000100000100000000000000000100200000100200000000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 11119
#last_grid gridRef16x792 runRef16x792

namespace Ref16x792
def rule := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 208, 211, 214, 215, 216, 217, 218, 220, 222, 228, 230, 236, 238, 240, 241, 244, 245]
def split : Second.Split 14 := ⟨7,12,2,4,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf00000000100200000000100000100000100200300400500000100000100200300400500000100000100000000000000000100200000100200000000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 208, 211, 214, 215, 216, 217, 218, 220, 222, 228, 230, 236, 238, 240, 241, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 208, 211, 214, 215, 216, 217, 218, 220, 222, 228, 230, 236, 238, 240, 241, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 11119 (start 17) gridRef16x792 := runRef16x792

theorem grid : Lift.gate 247 21 17 frame split 86807
    (Carrier.stop 247 schedule gridRef16x792) = true := by decide +kernel

theorem entered : Lift.Entry rule 86807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,48,40⟩ 246 17 86807
    (Carrier.stop 247 schedule gridRef16x792) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86807 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86807 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 208, 211, 214, 215, 216, 217, 218, 220, 222, 228, 230, 236, 238, 240, 241, 244, 245]

theorem transferred : RawEntry witness split 86807 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86807 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86807 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=86807) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86807+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=86807) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86807 frame ∧
      Highway (fun i => orbit v (86807+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x792
