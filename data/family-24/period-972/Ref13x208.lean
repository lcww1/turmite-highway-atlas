import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x208 259 0xc00000000000100000100000100000100000000100200300400500600700800000000100200300000000000000000100000100000000100000000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 14296
#last_grid gridRef13x208 runRef13x208

namespace Ref13x208
def rule := Lift.literal 258 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 236, 237, 246, 247, 249, 251, 253, 255, 256, 257]
def split : Second.Split 11 := ⟨1,7,4,7,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0xc00000000000100000100000100000100000000100200300400500600700800000000100200300000000000000000100000100000000100000000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 259 schedule :=
  Lift.checked (k:=258) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 236, 237, 246, 247, 249, 251, 253, 255, 256, 257]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=258) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 236, 237, 246, 247, 249, 251, 253, 255, 256, 257]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 259 schedule 14296 (start 23) gridRef13x208 := runRef13x208

theorem grid : Lift.gate 259 24 23 frame split 113384
    (Carrier.stop 259 schedule gridRef13x208) = true := by decide +kernel

theorem entered : Lift.Entry rule 113384 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,48,55⟩ 258 23 113384
    (Carrier.stop 259 schedule gridRef13x208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113384 ≤ 258 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113384 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 257 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 236, 237, 246, 247, 249, 251, 253, 255, 256, 257]

theorem transferred : RawEntry witness split 113384 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113384 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113384 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=113384) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113384+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=113384) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 258 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113384 frame ∧
      Highway (fun i => orbit v (113384+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=258) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x208
