import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x571 252 0xf01001101201301400000000100000100200000100200300400000000000000000100000000100200300400500000000000100200300400000000100200000000000100000000100200000000100000100000100000100000100000000100000100000100000000100200000100200300400000100000000000100200000000100000000100000000100000100200000000000100200300000100000100000100200300000100200300400500000000000000000000100200300000100000100000100200300400000100200000100200300000100200300000100000000000100200300000100200000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 12257
#last_grid gridRef16x571 runRef16x571

namespace Ref16x571
def rule := Lift.literal 251 [14, 30, 46, 62, 78, 93, 95, 96, 99, 103, 104, 105, 107, 111, 115, 118, 123, 125, 127, 131, 132, 133, 134, 135, 136, 142, 146, 148, 150, 154, 155, 156, 159, 161, 162, 164, 165, 167, 168, 171, 172, 173, 175, 180, 183, 184, 186, 188, 190, 191, 193, 195, 197, 199, 201, 202, 205, 206, 208, 209, 210, 213, 214, 219, 220, 221, 227, 228, 230, 231, 232, 233, 234, 239, 242, 244, 245]
def split : Second.Split 14 := ⟨9,0,13,2,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-9),.south⟩
def schedule := 0xf01001101201301400000000100000100200000100200300400000000000000000100000000100200300400500000000000100200300400000000100200000000000100000000100200000000100000100000100000100000100000000100000100000100000000100200000100200300400000100000000000100200000000100000000100000000100000100200000000000100200300000100000100000100200300000100200300400500000000000000000000100200300000100000100000100200300400000100200000100200300000100200300000100000000000100200300000100200000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 99, 103, 104, 105, 107, 111, 115, 118, 123, 125, 127, 131, 132, 133, 134, 135, 136, 142, 146, 148, 150, 154, 155, 156, 159, 161, 162, 164, 165, 167, 168, 171, 172, 173, 175, 180, 183, 184, 186, 188, 190, 191, 193, 195, 197, 199, 201, 202, 205, 206, 208, 209, 210, 213, 214, 219, 220, 221, 227, 228, 230, 231, 232, 233, 234, 239, 242, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=251) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 99, 103, 104, 105, 107, 111, 115, 118, 123, 125, 127, 131, 132, 133, 134, 135, 136, 142, 146, 148, 150, 154, 155, 156, 159, 161, 162, 164, 165, 167, 168, 171, 172, 173, 175, 180, 183, 184, 186, 188, 190, 191, 193, 195, 197, 199, 201, 202, 205, 206, 208, 209, 210, 213, 214, 219, 220, 221, 227, 228, 230, 231, 232, 233, 234, 239, 242, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 12257 (start 23) gridRef16x571 := runRef16x571

theorem grid : Lift.gate 252 24 23 frame split 103379
    (Carrier.stop 252 schedule gridRef16x571) = true := by decide +kernel

theorem entered : Lift.Entry rule 103379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,43,57⟩ 251 23 103379
    (Carrier.stop 252 schedule gridRef16x571) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103379 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [14, 30, 46, 62, 78, 93, 95, 96, 99, 103, 104, 105, 107, 111, 115, 118, 123, 125, 127, 131, 132, 133, 134, 135, 136, 142, 146, 148, 150, 154, 155, 156, 159, 161, 162, 164, 165, 167, 168, 171, 172, 173, 175, 180, 183, 184, 186, 188, 190, 191, 193, 195, 197, 199, 201, 202, 205, 206, 208, 209, 210, 213, 214, 219, 220, 221, 227, 228, 230, 231, 232, 233, 234, 239, 242, 244, 245]

theorem transferred : RawEntry witness split 103379 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103379 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103379+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103379 frame ∧
      Highway (fun i => orbit v (103379+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x571
