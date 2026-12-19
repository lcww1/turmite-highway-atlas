import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x245 238 0xc00000100000100000000100200000100000100000100200000000000000000100000100200300400500000000000100000000100200300400500600000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 13720
#last_grid gridRef13x245 runRef13x245

namespace Ref13x245
def rule := Lift.literal 237 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 204, 205, 207, 208, 209, 215, 217, 218, 219, 220, 221, 224, 226, 228, 231, 232, 234, 236]
def split : Second.Split 11 := ⟨6,9,6,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000100000100000000100200000100000100000100200000000000000000100000100200300400500000000000100000000100200300400500600000100200000000100200000000100000000100000100200300400000100200300400500600000000100000000000000100000100200000000000100000100000000100200000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 204, 205, 207, 208, 209, 215, 217, 218, 219, 220, 221, 224, 226, 228, 231, 232, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=237) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 204, 205, 207, 208, 209, 215, 217, 218, 219, 220, 221, 224, 226, 228, 231, 232, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 13720 (start 19) gridRef13x245 := runRef13x245

theorem grid : Lift.gate 238 20 19 frame split 74269
    (Carrier.stop 238 schedule gridRef13x245) = true := by decide +kernel

theorem entered : Lift.Entry rule 74269 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-26,39,48⟩ 237 19 74269
    (Carrier.stop 238 schedule gridRef13x245) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74269 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74269 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 154, 155, 157, 159, 160, 161, 164, 166, 167, 168, 169, 171, 172, 179, 184, 186, 187, 189, 190, 193, 194, 197, 204, 205, 207, 208, 209, 215, 217, 218, 219, 220, 221, 224, 226, 228, 231, 232, 234, 236]

theorem transferred : RawEntry witness split 74269 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74269 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74269 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74269) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74269+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74269) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74269 frame ∧
      Highway (fun i => orbit v (74269+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x245
