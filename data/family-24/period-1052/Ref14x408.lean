import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x408 214 0xd00000000100200000100000000000100000100000000100000100000100000000000000000000100200300000100000100200000000100200000100000100000100200000100000000100200300400000000100200300000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 6749
#last_grid gridRef14x408 runRef14x408

namespace Ref14x408
def rule := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 168, 171, 173, 175, 178, 179, 182, 184, 188, 189, 190, 191, 192, 193, 195, 197, 199, 200, 202, 204, 205, 206, 208, 211, 212]
def split : Second.Split 12 := ⟨7,1,7,2,9,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000000100200000100000000000100000100000000100000100000100000000000000000000100200300000100000100200000000100200000100000100000100200000100000000100200300400000000100200300000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 168, 171, 173, 175, 178, 179, 182, 184, 188, 189, 190, 191, 192, 193, 195, 197, 199, 200, 202, 204, 205, 206, 208, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 168, 171, 173, 175, 178, 179, 182, 184, 188, 189, 190, 191, 192, 193, 195, 197, 199, 200, 202, 204, 205, 206, 208, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 6749 (start 20) gridRef14x408 := runRef14x408

theorem grid : Lift.gate 214 13 20 frame split 48087
    (Carrier.stop 214 schedule gridRef14x408) = true := by decide +kernel

theorem entered : Lift.Entry rule 48087 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,38,32⟩ 213 20 48087
    (Carrier.stop 214 schedule gridRef14x408) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48087 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48087 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 168, 171, 173, 175, 178, 179, 182, 184, 188, 189, 190, 191, 192, 193, 195, 197, 199, 200, 202, 204, 205, 206, 208, 211, 212]

theorem transferred : RawEntry witness split 48087 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48087 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48087 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48087) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48087+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48087) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48087 frame ∧
      Highway (fun i => orbit v (48087+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x408
