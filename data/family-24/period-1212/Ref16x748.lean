import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x748 179 0xf00000100200300000000100000100200300400500600700800900000000100000100000100000100000100200300000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 4569
#last_grid gridRef16x748 runRef16x748

namespace Ref16x748
def rule := Lift.literal 178 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 157, 159, 160, 170, 172, 173, 177]
def split : Second.Split 14 := ⟨8,2,1,3,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100200300000000100000100200300400500600700800900000000100000100000100000100000100200300000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 157, 159, 160, 170, 172, 173, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=178) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 157, 159, 160, 170, 172, 173, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 4569 (start 25) gridRef16x748 := runRef16x748

theorem grid : Lift.gate 179 13 25 frame split 46027
    (Carrier.stop 179 schedule gridRef16x748) = true := by decide +kernel

theorem entered : Lift.Entry rule 46027 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,38,33⟩ 178 25 46027
    (Carrier.stop 179 schedule gridRef16x748) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46027 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46027 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 157, 159, 160, 170, 172, 173, 177]

theorem transferred : RawEntry witness split 46027 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46027 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46027 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46027) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46027+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46027) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46027 frame ∧
      Highway (fun i => orbit v (46027+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x748
