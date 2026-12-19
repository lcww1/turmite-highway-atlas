import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x270 224 0xc00000000000100000100000100200300000100000000100000100000100200000100000100200300400500000000100200000100000000100000000100200000100200000000100000000000100000100000100000000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 17040
#last_grid gridRef13x270 runRef13x270

namespace Ref13x270
def rule := Lift.literal 223 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 167, 169, 171, 173, 174, 175, 177, 178, 181, 184, 185, 187, 188, 190, 193, 194, 200, 202, 205, 207, 209, 210, 212, 216, 218, 220, 221, 222]
def split : Second.Split 11 := ⟨2,2,6,6,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00000000000100000100000100200300000100000000100000100000100200000100000100200300400500000000100200000100000000100000000100200000100200000000100000000000100000100000100000000100000000000100200300000100000000000100200300400500600000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 167, 169, 171, 173, 174, 175, 177, 178, 181, 184, 185, 187, 188, 190, 193, 194, 200, 202, 205, 207, 209, 210, 212, 216, 218, 220, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 167, 169, 171, 173, 174, 175, 177, 178, 181, 184, 185, 187, 188, 190, 193, 194, 200, 202, 205, 207, 209, 210, 212, 216, 218, 220, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 17040 (start 19) gridRef13x270 := runRef13x270

theorem grid : Lift.gate 224 15 19 frame split 93585
    (Carrier.stop 224 schedule gridRef13x270) = true := by decide +kernel

theorem entered : Lift.Entry rule 93585 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-23,40,49⟩ 223 19 93585
    (Carrier.stop 224 schedule gridRef13x270) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93585 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93585 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 154, 155, 156, 158, 162, 163, 164, 166, 167, 169, 171, 173, 174, 175, 177, 178, 181, 184, 185, 187, 188, 190, 193, 194, 200, 202, 205, 207, 209, 210, 212, 216, 218, 220, 221, 222]

theorem transferred : RawEntry witness split 93585 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93585 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93585 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93585) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93585+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93585) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93585 frame ∧
      Highway (fun i => orbit v (93585+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x270
