import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x154 207 0xd00e00f01001101201300000000000100200300000100200300400000000000000000000100200000000100200300000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 6600
#last_grid gridRef14x154 runRef14x154

namespace Ref14x154
def rule := Lift.literal 206 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 179, 180, 183, 184, 185, 186, 187, 188, 193, 197, 198, 199]
def split : Second.Split 12 := ⟨8,10,1,1,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00f01001101201300000000000100200300000100200300400000000000000000000100200000000100200300000100200300400000100000100200300000000100200300400000100200300000100200000000100200000100200000100200300000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 179, 180, 183, 184, 185, 186, 187, 188, 193, 197, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 179, 180, 183, 184, 185, 186, 187, 188, 193, 197, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 6600 (start 21) gridRef14x154 := runRef14x154

theorem grid : Lift.gate 207 20 21 frame split 61154
    (Carrier.stop 207 schedule gridRef14x154) = true := by decide +kernel

theorem entered : Lift.Entry rule 61154 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,41,40⟩ 206 21 61154
    (Carrier.stop 207 schedule gridRef14x154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61154 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61154 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 144, 147, 150, 151, 154, 158, 163, 164, 168, 170, 175, 179, 180, 183, 184, 185, 186, 187, 188, 193, 197, 198, 199]

theorem transferred : RawEntry witness split 61154 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61154 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61154 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61154) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61154+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=61154) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61154 frame ∧
      Highway (fun i => orbit v (61154+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x154
