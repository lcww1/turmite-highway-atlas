import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x886 243 0xf00000100200300000100200300000000100200300000100000000000100000100000000000000100200000000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 11532
#last_grid gridRef16x886 runRef16x886

namespace Ref16x886
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 217, 218, 219, 220, 222, 224, 225, 226, 228, 232, 233, 237, 241]
def split : Second.Split 14 := ⟨4,7,1,7,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000100200300000100200300000000100200300000100000000000100000100000000000000100200000000000100200300400000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 217, 218, 219, 220, 222, 224, 225, 226, 228, 232, 233, 237, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 217, 218, 219, 220, 222, 224, 225, 226, 228, 232, 233, 237, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 11532 (start 21) gridRef16x886 := runRef16x886

theorem grid : Lift.gate 243 20 21 frame split 96954
    (Carrier.stop 243 schedule gridRef16x886) = true := by decide +kernel

theorem entered : Lift.Entry rule 96954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,43,50⟩ 242 21 96954
    (Carrier.stop 243 schedule gridRef16x886) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96954 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 212, 213, 214, 217, 218, 219, 220, 222, 224, 225, 226, 228, 232, 233, 237, 241]

theorem transferred : RawEntry witness split 96954 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96954 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=96954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96954+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=96954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96954 frame ∧
      Highway (fun i => orbit v (96954+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x886
