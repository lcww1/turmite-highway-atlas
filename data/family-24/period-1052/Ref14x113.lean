import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x113 184 0xd00e00000000100000100000100000100000000000000000100200000100200300400000000100200300400500600700800900a00000000100200000100000000000100200000100000100200300400000100200000000100200300400000100000100000000000100000000100200300400000000100000000100200000100000000000100000000100000100000100000000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 5515
#last_grid gridRef14x113 runRef14x113

namespace Ref14x113
def rule := Lift.literal 183 [12, 26, 40, 54, 68, 82, 83, 85, 86, 87, 89, 91, 93, 94, 96, 97, 98, 100, 103, 104, 106, 107, 112, 113, 115, 116, 117, 119, 121, 126, 127, 130, 135, 137, 140, 141, 142, 144, 147, 148, 159, 160, 165, 168, 169, 170, 171, 172, 174, 176, 178, 180, 181]
def split : Second.Split 12 := ⟨9,2,3,0,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xd00e00000000100000100000100000100000000000000000100200000100200300400000000100200300400500600700800900a00000000100200000100000000000100200000100000100200300400000100200000000100200300400000100000100000000000100000000100200300400000000100000000100200000100000000000100000000100000100000100000000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[12, 26, 40, 54, 68, 82, 83, 85, 86, 87, 89, 91, 93, 94, 96, 97, 98, 100, 103, 104, 106, 107, 112, 113, 115, 116, 117, 119, 121, 126, 127, 130, 135, 137, 140, 141, 142, 144, 147, 148, 159, 160, 165, 168, 169, 170, 171, 172, 174, 176, 178, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=183) (rs:=[12, 26, 40, 54, 68, 82, 83, 85, 86, 87, 89, 91, 93, 94, 96, 97, 98, 100, 103, 104, 106, 107, 112, 113, 115, 116, 117, 119, 121, 126, 127, 130, 135, 137, 140, 141, 142, 144, 147, 148, 159, 160, 165, 168, 169, 170, 171, 172, 174, 176, 178, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5515 (start 18) gridRef14x113 := runRef14x113

theorem grid : Lift.gate 184 15 18 frame split 44318
    (Carrier.stop 184 schedule gridRef14x113) = true := by decide +kernel

theorem entered : Lift.Entry rule 44318 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,28,39⟩ 183 18 44318
    (Carrier.stop 184 schedule gridRef14x113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44318 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44318 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [12, 26, 40, 54, 68, 82, 83, 85, 86, 87, 89, 91, 93, 94, 96, 97, 98, 100, 103, 104, 106, 107, 112, 113, 115, 116, 117, 119, 121, 126, 127, 130, 135, 137, 140, 141, 142, 144, 147, 148, 159, 160, 165, 168, 169, 170, 171, 172, 174, 176, 178, 180, 181]

theorem transferred : RawEntry witness split 44318 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44318 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44318 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44318) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44318+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44318) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44318 frame ∧
      Highway (fun i => orbit v (44318+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x113
