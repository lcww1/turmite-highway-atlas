import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x167 221 0xd00000000000100200300000000000100000000100000000100200000000000000100000100000000100200300400000000000000000000100200000100200000100000000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 7732
#last_grid gridRef14x167 runRef14x167

namespace Ref14x167
def rule := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 178, 181, 184, 185, 186, 187, 188, 189, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 209, 211, 212, 213, 217, 218, 219]
def split : Second.Split 12 := ⟨8,9,1,1,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00000000000100200300000000000100000000100000000100200000000000000100000100000000100200300400000000000000000000100200000100200000100000000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 178, 181, 184, 185, 186, 187, 188, 189, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 209, 211, 212, 213, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 178, 181, 184, 185, 186, 187, 188, 189, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 209, 211, 212, 213, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 7732 (start 17) gridRef14x167 := runRef14x167

theorem grid : Lift.gate 221 27 17 frame split 60034
    (Carrier.stop 221 schedule gridRef14x167) = true := by decide +kernel

theorem entered : Lift.Entry rule 60034 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,35,42⟩ 220 17 60034
    (Carrier.stop 221 schedule gridRef14x167) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60034 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60034 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 176, 178, 181, 184, 185, 186, 187, 188, 189, 194, 195, 197, 199, 200, 201, 202, 205, 206, 208, 209, 211, 212, 213, 217, 218, 219]

theorem transferred : RawEntry witness split 60034 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60034 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60034 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60034) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60034+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60034) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60034 frame ∧
      Highway (fun i => orbit v (60034+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x167
