import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x232 254 0xc00000100200300000100200000100200300000100200000100200000100000000100000100000100200000100000100000000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 12007
#last_grid gridRef13x232 runRef13x232

namespace Ref13x232
def rule := Lift.literal 253 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 225, 228, 230, 232, 233, 235, 238, 241, 245, 248, 252]
def split : Second.Split 11 := ⟨7,0,7,1,9,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,23),.west⟩
def schedule := 0xc00000100200300000100200000100200300000100200000100200000100000000100000100000100200000100000100000000000100000000100000000100000100200000100200000000100000000100200300400500600000000100000100000000000000000100000100000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 254 schedule :=
  Lift.checked (k:=253) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 225, 228, 230, 232, 233, 235, 238, 241, 245, 248, 252]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=253) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 225, 228, 230, 232, 233, 235, 238, 241, 245, 248, 252]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 254 schedule 12007 (start 26) gridRef13x232 := runRef13x232

theorem grid : Lift.gate 254 19 26 frame split 98646
    (Carrier.stop 254 schedule gridRef13x232) = true := by decide +kernel

theorem entered : Lift.Entry rule 98646 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-17,51,48⟩ 253 26 98646
    (Carrier.stop 254 schedule gridRef13x232) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98646 ≤ 253 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98646 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 252 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 177, 178, 180, 181, 183, 185, 186, 187, 188, 189, 191, 193, 194, 201, 202, 204, 205, 208, 211, 213, 214, 216, 217, 219, 220, 221, 223, 225, 228, 230, 232, 233, 235, 238, 241, 245, 248, 252]

theorem transferred : RawEntry witness split 98646 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98646 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98646 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98646) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98646+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98646) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 253 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98646 frame ∧
      Highway (fun i => orbit v (98646+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=253) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x232
