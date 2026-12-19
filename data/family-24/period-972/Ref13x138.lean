import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x138 228 0xc00000100000000100000100200000100200300000000100000000000100200000000000000000000100000100200000100000000100000000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 12034
#last_grid gridRef13x138 runRef13x138

namespace Ref13x138
def rule := Lift.literal 227 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 191, 193, 194, 196, 199, 201, 202, 203, 204, 205, 206, 209, 210, 211, 213, 214, 218, 221, 223, 224, 226]
def split : Second.Split 11 := ⟨1,1,6,7,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000100000000100000100200000100200300000000100000000000100200000000000000000000100000100200000100000000100000000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 191, 193, 194, 196, 199, 201, 202, 203, 204, 205, 206, 209, 210, 211, 213, 214, 218, 221, 223, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=227) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 191, 193, 194, 196, 199, 201, 202, 203, 204, 205, 206, 209, 210, 211, 213, 214, 218, 221, 223, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 12034 (start 17) gridRef13x138 := runRef13x138

theorem grid : Lift.gate 228 13 17 frame split 67173
    (Carrier.stop 228 schedule gridRef13x138) = true := by decide +kernel

theorem entered : Lift.Entry rule 67173 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,38,41⟩ 227 17 67173
    (Carrier.stop 228 schedule gridRef13x138) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67173 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67173 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 191, 193, 194, 196, 199, 201, 202, 203, 204, 205, 206, 209, 210, 211, 213, 214, 218, 221, 223, 224, 226]

theorem transferred : RawEntry witness split 67173 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67173 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67173 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67173) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67173+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=67173) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67173 frame ∧
      Highway (fun i => orbit v (67173+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x138
