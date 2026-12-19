import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x285 209 0xd00000100000000000100200300400500600000100000000000000100000000100000100000100000100000000100200000100200000000100200300000000100000100000100200300000100200300400500000100200000100000000000100000100200000000100000000100000000000000100000100000100200000000100000000100000000000100200000100200000000000000000100000100000000100200300000000000100200000100000000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 32 "" 16384 15083
#last_grid gridRef14x285 runRef14x285

namespace Ref14x285
def rule := Lift.literal 208 [12, 26, 40, 54, 68, 83, 84, 85, 87, 88, 90, 91, 93, 96, 97, 98, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 118, 119, 121, 122, 124, 125, 128, 130, 132, 133, 134, 135, 137, 138, 140, 141, 144, 146, 147, 148, 150, 153, 159, 163, 165, 167, 168, 172, 173, 176, 179, 180, 182, 184, 186, 188, 189, 191, 192, 193, 194, 196, 203, 204, 205, 207]
def split : Second.Split 12 := ⟨1,10,12,8,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,6),.north⟩
def schedule := 0xd00000100000000000100200300400500600000100000000000000100000000100000100000100000100000000100200000100200000000100200300000000100000100000100200300000100200300400500000100200000100000000000100000100200000000100000000100000000000000100000100000100200000000100000000100000000000100200000100200000000000000000100000100000000100200300000000000100200000100000000100000000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[12, 26, 40, 54, 68, 83, 84, 85, 87, 88, 90, 91, 93, 96, 97, 98, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 118, 119, 121, 122, 124, 125, 128, 130, 132, 133, 134, 135, 137, 138, 140, 141, 144, 146, 147, 148, 150, 153, 159, 163, 165, 167, 168, 172, 173, 176, 179, 180, 182, 184, 186, 188, 189, 191, 192, 193, 194, 196, 203, 204, 205, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=208) (rs:=[12, 26, 40, 54, 68, 83, 84, 85, 87, 88, 90, 91, 93, 96, 97, 98, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 118, 119, 121, 122, 124, 125, 128, 130, 132, 133, 134, 135, 137, 138, 140, 141, 144, 146, 147, 148, 150, 153, 159, 163, 165, 167, 168, 172, 173, 176, 179, 180, 182, 184, 186, 188, 189, 191, 192, 193, 194, 196, 203, 204, 205, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 15083 (start 32) gridRef14x285 := runRef14x285

theorem grid : Lift.gate 209 28 32 frame split 90897
    (Carrier.stop 209 schedule gridRef14x285) = true := by decide +kernel

theorem entered : Lift.Entry rule 90897 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-19,52,42⟩ 208 32 90897
    (Carrier.stop 209 schedule gridRef14x285) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90897 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90897 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [12, 26, 40, 54, 68, 83, 84, 85, 87, 88, 90, 91, 93, 96, 97, 98, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 118, 119, 121, 122, 124, 125, 128, 130, 132, 133, 134, 135, 137, 138, 140, 141, 144, 146, 147, 148, 150, 153, 159, 163, 165, 167, 168, 172, 173, 176, 179, 180, 182, 184, 186, 188, 189, 191, 192, 193, 194, 196, 203, 204, 205, 207]

theorem transferred : RawEntry witness split 90897 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90897 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90897 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=90897) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90897+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=90897) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90897 frame ∧
      Highway (fun i => orbit v (90897+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x285
