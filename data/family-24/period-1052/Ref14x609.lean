import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x609 215 0xd00e00f01000000100000100000000100000100000000000000100200300400500600700000000100200300400000000100000100000000000000000100200300000000100000000000000100000100200000100200300400500000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 13785
#last_grid gridRef14x609 runRef14x609

namespace Ref14x609
def rule := Lift.literal 214 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 163, 165, 166, 167, 168, 170, 171, 175, 176, 177, 178, 179, 181, 183, 184, 189, 190, 198, 199, 200, 201, 203, 205, 206, 208, 210]
def split : Second.Split 12 := ⟨5,8,1,4,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xd00e00f01000000100000100000000100000100000000000000100200300400500600700000000100200300400000000100000100000000000000000100200300000000100000000000000100000100200000100200300400500000100200000100000100000100000100000100200000000100000000000000000100000100000000100200000000000100000000100200300000000000100200000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 163, 165, 166, 167, 168, 170, 171, 175, 176, 177, 178, 179, 181, 183, 184, 189, 190, 198, 199, 200, 201, 203, 205, 206, 208, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 163, 165, 166, 167, 168, 170, 171, 175, 176, 177, 178, 179, 181, 183, 184, 189, 190, 198, 199, 200, 201, 203, 205, 206, 208, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 13785 (start 27) gridRef14x609 := runRef14x609

theorem grid : Lift.gate 215 19 27 frame split 96424
    (Carrier.stop 215 schedule gridRef14x609) = true := by decide +kernel

theorem entered : Lift.Entry rule 96424 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-15,49,39⟩ 214 27 96424
    (Carrier.stop 215 schedule gridRef14x609) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96424 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96424 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 114, 115, 116, 120, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137, 139, 140, 143, 145, 147, 149, 151, 154, 160, 163, 165, 166, 167, 168, 170, 171, 175, 176, 177, 178, 179, 181, 183, 184, 189, 190, 198, 199, 200, 201, 203, 205, 206, 208, 210]

theorem transferred : RawEntry witness split 96424 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96424 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96424 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=96424) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96424+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=96424) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96424 frame ∧
      Highway (fun i => orbit v (96424+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x609
