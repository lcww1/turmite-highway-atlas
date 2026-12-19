import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x233 190 0xd00000000100000000000000100200000100200000100200000000000100000000000000000100000100200300000100200300000100000100000100000000000000100200000100200000100200000100200000000100000000100000100200300400000000100200000000000100000100200000100200000100200000000100200300400500600000100200300000000100200000000100200000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 4750
#last_grid gridRef14x233 runRef14x233

namespace Ref14x233
def rule := Lift.literal 189 [12, 26, 40, 54, 68, 81, 82, 84, 86, 89, 90, 93, 94, 98, 105, 106, 109, 112, 115, 117, 118, 119, 122, 123, 128, 130, 131, 133, 134, 137, 140, 143, 146, 147, 148, 149, 151, 153, 155, 159, 163, 165, 166, 167, 168, 169, 171, 172, 173, 176, 179, 182, 183, 184, 185, 187, 188]
def split : Second.Split 12 := ⟨1,6,12,8,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-16),.south⟩
def schedule := 0xd00000000100000000000000100200000100200000100200000000000100000000000000000100000100200300000100200300000100000100000100000000000000100200000100200000100200000100200000000100000000100000100200300400000000100200000000000100000100200000100200000100200000000100200300400500600000100200300000000100200000000100200000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 89, 90, 93, 94, 98, 105, 106, 109, 112, 115, 117, 118, 119, 122, 123, 128, 130, 131, 133, 134, 137, 140, 143, 146, 147, 148, 149, 151, 153, 155, 159, 163, 165, 166, 167, 168, 169, 171, 172, 173, 176, 179, 182, 183, 184, 185, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 89, 90, 93, 94, 98, 105, 106, 109, 112, 115, 117, 118, 119, 122, 123, 128, 130, 131, 133, 134, 137, 140, 143, 146, 147, 148, 149, 151, 153, 155, 159, 163, 165, 166, 167, 168, 169, 171, 172, 173, 176, 179, 182, 183, 184, 185, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4750 (start 17) gridRef14x233 := runRef14x233

theorem grid : Lift.gate 190 13 17 frame split 44617
    (Carrier.stop 190 schedule gridRef14x233) = true := by decide +kernel

theorem entered : Lift.Entry rule 44617 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,37,35⟩ 189 17 44617
    (Carrier.stop 190 schedule gridRef14x233) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44617 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44617 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 84, 86, 89, 90, 93, 94, 98, 105, 106, 109, 112, 115, 117, 118, 119, 122, 123, 128, 130, 131, 133, 134, 137, 140, 143, 146, 147, 148, 149, 151, 153, 155, 159, 163, 165, 166, 167, 168, 169, 171, 172, 173, 176, 179, 182, 183, 184, 185, 187, 188]

theorem transferred : RawEntry witness split 44617 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44617 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44617 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44617) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44617+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44617) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44617 frame ∧
      Highway (fun i => orbit v (44617+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x233
