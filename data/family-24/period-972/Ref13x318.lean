import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x318 221 0xc00d00000000000000000100200000000100200000100200000000000100000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 14428
#last_grid gridRef13x318 runRef13x318

namespace Ref13x318
def rule := Lift.literal 220 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 202, 203, 204, 207, 210, 211, 214, 215, 216, 217, 218]
def split : Second.Split 11 := ⟨2,6,6,6,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00d00000000000000000100200000000100200000100200000000000100000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 202, 203, 204, 207, 210, 211, 214, 215, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=220) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 202, 203, 204, 207, 210, 211, 214, 215, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 14428 (start 18) gridRef13x318 := runRef13x318

theorem grid : Lift.gate 221 13 18 frame split 82693
    (Carrier.stop 221 schedule gridRef13x318) = true := by decide +kernel

theorem entered : Lift.Entry rule 82693 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,42,43⟩ 220 18 82693
    (Carrier.stop 221 schedule gridRef13x318) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82693 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82693 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 202, 203, 204, 207, 210, 211, 214, 215, 216, 217, 218]

theorem transferred : RawEntry witness split 82693 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82693 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82693 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=82693) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82693+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=82693) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82693 frame ∧
      Highway (fun i => orbit v (82693+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x318
