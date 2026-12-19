import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x464 202 0x1000000100000100000100200300400500600000000100000000000100200000100000000100000100200300400000100200300000000100000000100000000100200300000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 5056
#last_grid gridRef17x464 runRef17x464

namespace Ref17x464
def rule := Lift.literal 201 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 178, 179, 181, 184, 185, 186, 188, 189, 196, 198, 200]
def split : Second.Split 15 := ⟨10,12,15,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100000100000100200300400500600000000100000000000100200000100000000100000100200300400000100200300000000100000000100000000100200300000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 178, 179, 181, 184, 185, 186, 188, 189, 196, 198, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=201) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 178, 179, 181, 184, 185, 186, 188, 189, 196, 198, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 5056 (start 26) gridRef17x464 := runRef17x464

theorem grid : Lift.gate 202 20 26 frame split 43749
    (Carrier.stop 202 schedule gridRef17x464) = true := by decide +kernel

theorem entered : Lift.Entry rule 43749 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-14,37,31⟩ 201 26 43749
    (Carrier.stop 202 schedule gridRef17x464) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43749 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43749 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 178, 179, 181, 184, 185, 186, 188, 189, 196, 198, 200]

theorem transferred : RawEntry witness split 43749 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43749 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43749 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43749) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43749+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=43749) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43749 frame ∧
      Highway (fun i => orbit v (43749+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x464
