import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x077 226 0xc00d00000100200000000100200000000000100200000000000000100000100000100200000000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 9384
#last_grid gridRef13x077 runRef13x077

namespace Ref13x077
def rule := Lift.literal 225 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 204, 206, 208, 209, 210, 211, 214, 215, 216, 219, 220, 223]
def split : Second.Split 11 := ⟨8,3,6,0,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00000100200000000100200000000000100200000000000000100000100000100200000000100000000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 204, 206, 208, 209, 210, 211, 214, 215, 216, 219, 220, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=225) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 204, 206, 208, 209, 210, 211, 214, 215, 216, 219, 220, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 9384 (start 17) gridRef13x077 := runRef13x077

theorem grid : Lift.gate 226 13 17 frame split 56293
    (Carrier.stop 226 schedule gridRef13x077) = true := by decide +kernel

theorem entered : Lift.Entry rule 56293 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,37,37⟩ 225 17 56293
    (Carrier.stop 226 schedule gridRef13x077) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56293 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56293 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 198, 200, 201, 204, 206, 208, 209, 210, 211, 214, 215, 216, 219, 220, 223]

theorem transferred : RawEntry witness split 56293 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56293 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56293 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56293) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56293+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=56293) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56293 frame ∧
      Highway (fun i => orbit v (56293+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x077
