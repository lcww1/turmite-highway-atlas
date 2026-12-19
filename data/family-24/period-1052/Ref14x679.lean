import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x679 252 0xd00e00f01000000000000100200000000000100200300400000000000100000000100200300400500000000100000100200300400000000000100200300400000100200300000000000100000000100200300000100200300000100000100000000000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 10277
#last_grid gridRef14x679 runRef14x679

namespace Ref14x679
def rule := Lift.literal 251 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 187, 188, 190, 192, 196, 200, 201, 203, 204, 205, 209, 214, 215, 216, 221, 223, 224, 230, 231, 233, 234, 235, 240, 241, 242, 245, 246, 247]
def split : Second.Split 12 := ⟨5,2,9,4,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f01000000000000100200000000000100200300400000000000100000000100200300400500000000100000100200300400000000000100200300400000100200300000000000100000000100200300000100200300000100000100000000000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 187, 188, 190, 192, 196, 200, 201, 203, 204, 205, 209, 214, 215, 216, 221, 223, 224, 230, 231, 233, 234, 235, 240, 241, 242, 245, 246, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=251) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 187, 188, 190, 192, 196, 200, 201, 203, 204, 205, 209, 214, 215, 216, 221, 223, 224, 230, 231, 233, 234, 235, 240, 241, 242, 245, 246, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 10277 (start 26) gridRef14x679 := runRef14x679

theorem grid : Lift.gate 252 16 26 frame split 95150
    (Carrier.stop 252 schedule gridRef14x679) = true := by decide +kernel

theorem entered : Lift.Entry rule 95150 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-33,46,51⟩ 251 26 95150
    (Carrier.stop 252 schedule gridRef14x679) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95150 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95150 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 187, 188, 190, 192, 196, 200, 201, 203, 204, 205, 209, 214, 215, 216, 221, 223, 224, 230, 231, 233, 234, 235, 240, 241, 242, 245, 246, 247]

theorem transferred : RawEntry witness split 95150 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95150 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95150 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95150) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95150+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=95150) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95150 frame ∧
      Highway (fun i => orbit v (95150+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x679
