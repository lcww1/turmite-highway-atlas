import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1247 187 0x1000000000100200300000000000100000100000100000000000100000100000100200000100000000100000100200000000100200300000100200300000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 3469
#last_grid gridRef17x1247 runRef17x1247

namespace Ref17x1247
def rule := Lift.literal 186 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 150, 154, 155, 158, 160, 161, 163, 166, 168, 170, 171, 172, 174, 176, 178, 179, 180, 184, 185]
def split : Second.Split 15 := ⟨5,7,15,7,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000100200300000000000100000100000100000000000100000100000100200000100000000100000100200000000100200300000100200300000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 150, 154, 155, 158, 160, 161, 163, 166, 168, 170, 171, 172, 174, 176, 178, 179, 180, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 150, 154, 155, 158, 160, 161, 163, 166, 168, 170, 171, 172, 174, 176, 178, 179, 180, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3469 (start 22) gridRef17x1247 := runRef17x1247

theorem grid : Lift.gate 187 14 22 frame split 50343
    (Carrier.stop 187 schedule gridRef17x1247) = true := by decide +kernel

theorem entered : Lift.Entry rule 50343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,45,32⟩ 186 22 50343
    (Carrier.stop 187 schedule gridRef17x1247) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50343 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 150, 154, 155, 158, 160, 161, 163, 166, 168, 170, 171, 172, 174, 176, 178, 179, 180, 184, 185]

theorem transferred : RawEntry witness split 50343 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50343 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50343+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50343 frame ∧
      Highway (fun i => orbit v (50343+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1247
