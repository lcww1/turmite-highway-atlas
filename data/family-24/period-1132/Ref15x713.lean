import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x713 206 0xe00f01001100000000000000000000000000100200300400500600700800900000000000100000100200300000100200300400000000100000000100200000000000100200300000100200300400500600700800000100000100000100000100200300000000000000100200000100000100000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4703
#last_grid gridRef15x713 runRef15x713

namespace Ref15x713
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 131, 133, 136, 137, 138, 139, 143, 145, 147, 149, 158, 162, 163, 164, 167, 168, 170, 171, 176, 180, 182, 183, 184, 194, 195, 196, 197, 198, 199, 200, 201]
def split : Second.Split 13 := ⟨4,2,13,6,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01001100000000000000000000000000100200300400500600700800900000000000100000100200300000100200300400000000100000000100200000000000100200300000100200300400500600700800000100000100000100000100200300000000000000100200000100000100000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 131, 133, 136, 137, 138, 139, 143, 145, 147, 149, 158, 162, 163, 164, 167, 168, 170, 171, 176, 180, 182, 183, 184, 194, 195, 196, 197, 198, 199, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 131, 133, 136, 137, 138, 139, 143, 145, 147, 149, 158, 162, 163, 164, 167, 168, 170, 171, 176, 180, 182, 183, 184, 194, 195, 196, 197, 198, 199, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 4703 (start 13) gridRef15x713 := runRef15x713

theorem grid : Lift.gate 206 13 13 frame split 45159
    (Carrier.stop 206 schedule gridRef15x713) = true := by decide +kernel

theorem entered : Lift.Entry rule 45159 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,31,33⟩ 205 13 45159
    (Carrier.stop 206 schedule gridRef15x713) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45159 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45159 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 131, 133, 136, 137, 138, 139, 143, 145, 147, 149, 158, 162, 163, 164, 167, 168, 170, 171, 176, 180, 182, 183, 184, 194, 195, 196, 197, 198, 199, 200, 201]

theorem transferred : RawEntry witness split 45159 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45159 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45159 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45159) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45159+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45159) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45159 frame ∧
      Highway (fun i => orbit v (45159+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x713
