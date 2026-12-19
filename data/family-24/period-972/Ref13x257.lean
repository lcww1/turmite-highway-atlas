import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x257 216 0xc00d00e00f01001101200000000000000100200000000000100000000000100000000100000100000000100000100200000000000000000000000000000100000100200000000100200300000000100200300000000100200300000100200000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 10414
#last_grid gridRef13x257 runRef13x257

namespace Ref13x257
def rule := Lift.literal 215 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 159, 160, 164, 165, 169, 170, 173, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 191, 193, 194, 196, 197, 198, 200, 201, 202, 205, 206, 207, 208]
def split : Second.Split 11 := ⟨6,8,6,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00f01001101200000000000000100200000000000100000000000100000000100000100000000100000100200000000000000000000000000000100000100200000000100200300000000100200300000000100200300000100200000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 159, 160, 164, 165, 169, 170, 173, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 191, 193, 194, 196, 197, 198, 200, 201, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 159, 160, 164, 165, 169, 170, 173, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 191, 193, 194, 196, 197, 198, 200, 201, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 10414 (start 20) gridRef13x257 := runRef13x257

theorem grid : Lift.gate 216 15 20 frame split 59509
    (Carrier.stop 216 schedule gridRef13x257) = true := by decide +kernel

theorem entered : Lift.Entry rule 59509 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,42,34⟩ 215 20 59509
    (Carrier.stop 216 schedule gridRef13x257) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59509 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59509 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 159, 160, 164, 165, 169, 170, 173, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 188, 189, 191, 193, 194, 196, 197, 198, 200, 201, 202, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 59509 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59509 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59509 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59509) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59509+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=59509) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59509 frame ∧
      Highway (fun i => orbit v (59509+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x257
