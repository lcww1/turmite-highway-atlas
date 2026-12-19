import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x132 191 0xd00e00f00000000000100200000000000000100000000000000100200300400500000000000100000000100000100200000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 11519
#last_grid gridRef14x132 runRef14x132

namespace Ref14x132
def rule := Lift.literal 190 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 161, 163, 164, 166, 167, 168, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187]
def split : Second.Split 12 := ⟨0,10,2,9,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xd00e00f00000000000100200000000000000100000000000000100200300400500000000000100000000100000100200000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 161, 163, 164, 166, 167, 168, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=190) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 161, 163, 164, 166, 167, 168, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 11519 (start 24) gridRef14x132 := runRef14x132

theorem grid : Lift.gate 191 19 24 frame split 94519
    (Carrier.stop 191 schedule gridRef14x132) = true := by decide +kernel

theorem entered : Lift.Entry rule 94519 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,47,52⟩ 190 24 94519
    (Carrier.stop 191 schedule gridRef14x132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94519 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94519 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 161, 163, 164, 166, 167, 168, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187]

theorem transferred : RawEntry witness split 94519 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94519 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94519 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94519) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94519+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94519) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94519 frame ∧
      Highway (fun i => orbit v (94519+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x132
