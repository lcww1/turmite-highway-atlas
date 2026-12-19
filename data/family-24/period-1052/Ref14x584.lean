import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x584 151 0xd00000000000000000100000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1532
#last_grid gridRef14x584 runRef14x584

namespace Ref14x584
def rule := Lift.literal 150 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 145, 146, 147, 148, 149]
def split : Second.Split 12 := ⟨5,10,0,4,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000000000100000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 145, 146, 147, 148, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 145, 146, 147, 148, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 1532 (start 11) gridRef14x584 := runRef14x584

theorem grid : Lift.gate 151 19 11 frame split 20090
    (Carrier.stop 151 schedule gridRef14x584) = true := by decide +kernel

theorem entered : Lift.Entry rule 20090 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-14,28,28⟩ 150 11 20090
    (Carrier.stop 151 schedule gridRef14x584) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20090 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20090 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 145, 146, 147, 148, 149]

theorem transferred : RawEntry witness split 20090 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20090 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20090 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20090) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20090+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20090) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20090 frame ∧
      Highway (fun i => orbit v (20090+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x584
