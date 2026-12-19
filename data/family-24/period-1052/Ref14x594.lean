import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x594 238 0xd00e00f01001101200000000100000000100200300000000100000000100200300000100000100000000000100200000000000100200000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 10899
#last_grid gridRef14x594 runRef14x594

namespace Ref14x594
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 210, 211, 213, 215, 219, 220, 222, 223, 227, 228, 230, 231]
def split : Second.Split 12 := ⟨4,1,9,5,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f01001101200000000100000000100200300000000100000000100200300000100000100000000000100200000000000100200000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 210, 211, 213, 215, 219, 220, 222, 223, 227, 228, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 210, 211, 213, 215, 219, 220, 222, 223, 227, 228, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 10899 (start 22) gridRef14x594 := runRef14x594

theorem grid : Lift.gate 238 16 22 frame split 95246
    (Carrier.stop 238 schedule gridRef14x594) = true := by decide +kernel

theorem entered : Lift.Entry rule 95246 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-30,42,48⟩ 237 22 95246
    (Carrier.stop 238 schedule gridRef14x594) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95246 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95246 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 204, 205, 206, 209, 210, 211, 213, 215, 219, 220, 222, 223, 227, 228, 230, 231]

theorem transferred : RawEntry witness split 95246 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95246 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95246 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95246) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95246+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95246) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95246 frame ∧
      Highway (fun i => orbit v (95246+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x594
