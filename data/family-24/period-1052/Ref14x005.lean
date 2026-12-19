import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x005 196 0xd00000100000000000100200300000100000000000100200000100000100200300000100200000100000100000100000000000000100000000000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5535
#last_grid gridRef14x005 runRef14x005

namespace Ref14x005
def rule := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 177, 179, 182, 183, 184, 186, 190, 191, 192, 194]
def split : Second.Split 12 := ⟨9,10,7,0,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000000000100200300000100000000000100200000100000100200300000100200000100000100000100000000000000100000000000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 177, 179, 182, 183, 184, 186, 190, 191, 192, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=195) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 177, 179, 182, 183, 184, 186, 190, 191, 192, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 5535 (start 17) gridRef14x005 := runRef14x005

theorem grid : Lift.gate 196 13 17 frame split 44155
    (Carrier.stop 196 schedule gridRef14x005) = true := by decide +kernel

theorem entered : Lift.Entry rule 44155 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,38,31⟩ 195 17 44155
    (Carrier.stop 196 schedule gridRef14x005) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44155 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44155 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 158, 159, 161, 162, 163, 164, 166, 168, 170, 173, 177, 179, 182, 183, 184, 186, 190, 191, 192, 194]

theorem transferred : RawEntry witness split 44155 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44155 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44155 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44155) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44155+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44155) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44155 frame ∧
      Highway (fun i => orbit v (44155+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x005
