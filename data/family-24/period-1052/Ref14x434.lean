import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x434 190 0xd00000100000000100000100000100000000100200000000000100200000100000000000000000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4332
#last_grid gridRef14x434 runRef14x434

namespace Ref14x434
def rule := Lift.literal 189 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 178, 179, 181, 183, 185, 186, 188]
def split : Second.Split 12 := ⟨3,0,5,6,10,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000100000000100000100000100000000100200000000000100200000100000000000000000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 178, 179, 181, 183, 185, 186, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 178, 179, 181, 183, 185, 186, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4332 (start 15) gridRef14x434 := runRef14x434

theorem grid : Lift.gate 190 13 15 frame split 31809
    (Carrier.stop 190 schedule gridRef14x434) = true := by decide +kernel

theorem entered : Lift.Entry rule 31809 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-19,30,30⟩ 189 15 31809
    (Carrier.stop 190 schedule gridRef14x434) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31809 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31809 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 166, 167, 168, 170, 173, 174, 175, 178, 179, 181, 183, 185, 186, 188]

theorem transferred : RawEntry witness split 31809 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31809 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31809 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31809) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31809+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31809) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31809 frame ∧
      Highway (fun i => orbit v (31809+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x434
