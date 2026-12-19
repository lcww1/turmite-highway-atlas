import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x297 151 0xd00e00f01001101200000100200300000100200300400000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1525
#last_grid gridRef14x297 runRef14x297

namespace Ref14x297
def rule := Lift.literal 150 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 140, 144]
def split : Second.Split 12 := ⟨2,0,11,7,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xd00e00f01001101200000100200300000100200300400000000000100200300400500000000100200300000100000100000000000000000000100200000100200000100200000000100000100000100000100200000100200000100200300400500600700000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 140, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 140, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 1525 (start 11) gridRef14x297 := runRef14x297

theorem grid : Lift.gate 151 21 11 frame split 20940
    (Carrier.stop 151 schedule gridRef14x297) = true := by decide +kernel

theorem entered : Lift.Entry rule 20940 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,29⟩ 150 11 20940
    (Carrier.stop 151 schedule gridRef14x297) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20940 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20940 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [12, 26, 40, 54, 68, 81, 82, 83, 91, 94, 97, 99, 101, 103, 104, 107, 110, 113, 114, 115, 116, 117, 118, 120, 122, 126, 127, 133, 134, 135, 140, 144]

theorem transferred : RawEntry witness split 20940 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20940 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20940 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20940) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20940+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20940) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20940 frame ∧
      Highway (fun i => orbit v (20940+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x297
