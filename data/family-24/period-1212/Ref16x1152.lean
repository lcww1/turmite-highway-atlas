import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1152 241 0xf01001101201300000000000000100200000100000100000100200300400500600700800900000000000100000000000100000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 11795
#last_grid gridRef16x1152 runRef16x1152

namespace Ref16x1152
def rule := Lift.literal 240 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 211, 213, 214, 215, 225, 227, 229, 232, 233, 234, 235]
def split : Second.Split 14 := ⟨6,1,2,5,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf01001101201300000000000000100200000100000100000100200300400500600700800900000000000100000000000100000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 211, 213, 214, 215, 225, 227, 229, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 211, 213, 214, 215, 225, 227, 229, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 11795 (start 17) gridRef16x1152 := runRef16x1152

theorem grid : Lift.gate 241 29 17 frame split 96931
    (Carrier.stop 241 schedule gridRef16x1152) = true := by decide +kernel

theorem entered : Lift.Entry rule 96931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-28,44,51⟩ 240 17 96931
    (Carrier.stop 241 schedule gridRef16x1152) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96931 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 211, 213, 214, 215, 225, 227, 229, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 96931 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96931 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=96931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96931+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=96931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96931 frame ∧
      Highway (fun i => orbit v (96931+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1152
