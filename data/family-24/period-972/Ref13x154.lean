import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x154 210 0xc00000100200300400000100000000000000100000100000100000100000000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300400500600000000100000000000100200300400500000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 9739
#last_grid gridRef13x154 runRef13x154

namespace Ref13x154
def rule := Lift.literal 209 [11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 89, 90, 91, 93, 94, 101, 102, 103, 104, 117, 130, 143, 156, 169, 186, 187, 188, 189, 190, 192, 194, 196, 198, 199, 200, 201, 203, 208]
def split : Second.Split 11 := ⟨7,7,1,1,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,16),.north⟩
def schedule := 0xc00000100200300400000100000000000000100000100000100000100000000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200300400500600000000100000000000100200300400500000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 89, 90, 91, 93, 94, 101, 102, 103, 104, 117, 130, 143, 156, 169, 186, 187, 188, 189, 190, 192, 194, 196, 198, 199, 200, 201, 203, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=209) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 89, 90, 91, 93, 94, 101, 102, 103, 104, 117, 130, 143, 156, 169, 186, 187, 188, 189, 190, 192, 194, 196, 198, 199, 200, 201, 203, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 9739 (start 21) gridRef13x154 := runRef13x154

theorem grid : Lift.gate 210 20 21 frame split 83933
    (Carrier.stop 210 schedule gridRef13x154) = true := by decide +kernel

theorem entered : Lift.Entry rule 83933 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,42,48⟩ 209 21 83933
    (Carrier.stop 210 schedule gridRef13x154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83933 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83933 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 89, 90, 91, 93, 94, 101, 102, 103, 104, 117, 130, 143, 156, 169, 186, 187, 188, 189, 190, 192, 194, 196, 198, 199, 200, 201, 203, 208]

theorem transferred : RawEntry witness split 83933 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83933 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83933 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83933) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83933+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83933) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83933 frame ∧
      Highway (fun i => orbit v (83933+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x154
