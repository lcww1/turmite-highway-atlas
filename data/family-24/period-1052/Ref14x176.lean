import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x176 196 0xd00e00000000000100200000000100000000000000000000100200000000000000000100000000000000000000000000100200300000000000100200300400500000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4684
#last_grid gridRef14x176 runRef14x176

namespace Ref14x176
def rule := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 158, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193]
def split : Second.Split 12 := ⟨8,8,5,1,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00000000000100200000000100000000000000000000100200000000000000000100000000000000000000000000100200300000000000100200300400500000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 158, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 158, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 4684 (start 15) gridRef14x176 := runRef14x176

theorem grid : Lift.gate 196 13 15 frame split 35221
    (Carrier.stop 196 schedule gridRef14x176) = true := by decide +kernel

theorem entered : Lift.Entry rule 35221 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-19,31,31⟩ 195 15 35221
    (Carrier.stop 196 schedule gridRef14x176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35221 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35221 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 158, 159, 160, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 175, 176, 177, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 193]

theorem transferred : RawEntry witness split 35221 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35221 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35221 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35221) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35221+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35221) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35221 frame ∧
      Highway (fun i => orbit v (35221+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x176
