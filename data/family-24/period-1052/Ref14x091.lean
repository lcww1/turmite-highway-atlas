import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x091 145 0xd00000100000000000100200300400500600700800000100200300400000100000100200000000100200300400000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1889
#last_grid gridRef14x091 runRef14x091

namespace Ref14x091
def rule := Lift.literal 144 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 130, 139, 140, 141, 143]
def split : Second.Split 12 := ⟨9,3,12,0,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000000000100200300400500600700800000100200300400000100000100200000000100200300400000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 130, 139, 140, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=144) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 130, 139, 140, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 1889 (start 11) gridRef14x091 := runRef14x091

theorem grid : Lift.gate 145 13 11 frame split 20779
    (Carrier.stop 145 schedule gridRef14x091) = true := by decide +kernel

theorem entered : Lift.Entry rule 20779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 144 11 20779
    (Carrier.stop 145 schedule gridRef14x091) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20779 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 130, 139, 140, 141, 143]

theorem transferred : RawEntry witness split 20779 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20779 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20779+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20779 frame ∧
      Highway (fun i => orbit v (20779+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x091
