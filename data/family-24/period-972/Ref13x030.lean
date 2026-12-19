import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x030 196 0xc00000100200000000100000000000100200300000100200000000100000100200000000100200000100200000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 8267
#last_grid gridRef13x030 runRef13x030

namespace Ref13x030
def rule := Lift.literal 195 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 169, 172, 173, 176, 178, 179, 182, 186, 187, 188, 190, 191, 194]
def split : Second.Split 11 := ⟨8,7,5,0,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100200000000100000000000100200300000100200000000100000100200000000100200000100200000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 169, 172, 173, 176, 178, 179, 182, 186, 187, 188, 190, 191, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 169, 172, 173, 176, 178, 179, 182, 186, 187, 188, 190, 191, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 8267 (start 17) gridRef13x030 := runRef13x030

theorem grid : Lift.gate 196 13 17 frame split 48275
    (Carrier.stop 196 schedule gridRef13x030) = true := by decide +kernel

theorem entered : Lift.Entry rule 48275 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,34,37⟩ 195 17 48275
    (Carrier.stop 196 schedule gridRef13x030) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48275 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48275 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 169, 172, 173, 176, 178, 179, 182, 186, 187, 188, 190, 191, 194]

theorem transferred : RawEntry witness split 48275 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48275 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48275 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48275) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48275+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48275) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48275 frame ∧
      Highway (fun i => orbit v (48275+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x030
