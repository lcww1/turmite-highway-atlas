import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1334 195 0x1000000000100200300000100000000000100000000000100200300400000100200000000100200000000100000000100000000000000100000100200000000100200000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 7865
#last_grid gridRef17x1334 runRef17x1334

namespace Ref17x1334
def rule := Lift.literal 194 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 153, 154, 157, 159, 160, 161, 162, 164, 165, 167, 168, 171, 172, 175, 180, 181, 182, 184, 185, 186, 188, 192, 193]
def split : Second.Split 15 := ⟨5,13,6,7,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000100200300000100000000000100000000000100200300400000100200000000100200000000100000000100000000000000100000100200000000100200000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 153, 154, 157, 159, 160, 161, 162, 164, 165, 167, 168, 171, 172, 175, 180, 181, 182, 184, 185, 186, 188, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=194) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 153, 154, 157, 159, 160, 161, 162, 164, 165, 167, 168, 171, 172, 175, 180, 181, 182, 184, 185, 186, 188, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 7865 (start 19) gridRef17x1334 := runRef17x1334

theorem grid : Lift.gate 195 13 19 frame split 70519
    (Carrier.stop 195 schedule gridRef17x1334) = true := by decide +kernel

theorem entered : Lift.Entry rule 70519 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,39,43⟩ 194 19 70519
    (Carrier.stop 195 schedule gridRef17x1334) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70519 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70519 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 153, 154, 157, 159, 160, 161, 162, 164, 165, 167, 168, 171, 172, 175, 180, 181, 182, 184, 185, 186, 188, 192, 193]

theorem transferred : RawEntry witness split 70519 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70519 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70519 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70519) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70519+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70519) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70519 frame ∧
      Highway (fun i => orbit v (70519+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1334
