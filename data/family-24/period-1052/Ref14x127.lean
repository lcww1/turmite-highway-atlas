import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x127 237 0xd00000100200300000000000000100200000100200300000100000100200000000100200000000000000100000000000000000000100200300000000100200300400000000100000100000000100200300400500000000000000000000100000100000100000100000100000000000100200000100000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 12067
#last_grid gridRef14x127 runRef14x127

namespace Ref14x127
def rule := Lift.literal 236 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 197, 198, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 215, 216, 219, 221, 225, 228, 229, 230, 231, 235]
def split : Second.Split 12 := ⟨9,1,2,0,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xd00000100200300000000000000100200000100200300000100000100200000000100200000000000000100000000000000000000100200300000000100200300400000000100000100000000100200300400500000000000000000000100000100000100000100000100000000000100200000100000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 197, 198, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 215, 216, 219, 221, 225, 228, 229, 230, 231, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=236) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 197, 198, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 215, 216, 219, 221, 225, 228, 229, 230, 231, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 12067 (start 28) gridRef14x127 := runRef14x127

theorem grid : Lift.gate 237 13 28 frame split 90463
    (Carrier.stop 237 schedule gridRef14x127) = true := by decide +kernel

theorem entered : Lift.Entry rule 90463 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-18,53,41⟩ 236 28 90463
    (Carrier.stop 237 schedule gridRef14x127) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90463 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90463 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 197, 198, 202, 203, 204, 205, 206, 207, 209, 210, 211, 212, 215, 216, 219, 221, 225, 228, 229, 230, 231, 235]

theorem transferred : RawEntry witness split 90463 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90463 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90463 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=90463) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90463+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=90463) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90463 frame ∧
      Highway (fun i => orbit v (90463+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x127
