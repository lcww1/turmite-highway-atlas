import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x559 160 0xd00e00000000000000000100000000000100000000100200000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1584
#last_grid gridRef14x559 runRef14x559

namespace Ref14x559
def rule := Lift.literal 159 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 146, 147, 149, 150, 151, 153, 154, 155, 156, 157]
def split : Second.Split 12 := ⟨3,10,0,6,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00000000000000000100000000000100000000100200000100000100000000100200300400000100200300400500600000100000100000100000100200000100200300400500000000000100200300400500000100200300000100200300000000100000000100000000100000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 146, 147, 149, 150, 151, 153, 154, 155, 156, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=159) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 146, 147, 149, 150, 151, 153, 154, 155, 156, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 1584 (start 11) gridRef14x559 := runRef14x559

theorem grid : Lift.gate 160 19 11 frame split 20234
    (Carrier.stop 160 schedule gridRef14x559) = true := by decide +kernel

theorem entered : Lift.Entry rule 20234 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-14,28,28⟩ 159 11 20234
    (Carrier.stop 160 schedule gridRef14x559) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20234 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20234 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 99, 103, 109, 110, 111, 117, 120, 122, 124, 126, 133, 138, 139, 141, 143, 146, 147, 149, 150, 151, 153, 154, 155, 156, 157]

theorem transferred : RawEntry witness split 20234 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20234 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20234 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20234) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20234+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20234) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20234 frame ∧
      Highway (fun i => orbit v (20234+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x559
