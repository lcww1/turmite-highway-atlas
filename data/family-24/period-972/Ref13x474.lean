import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x474 224 0xc00000000100200300400500600000100000000100200300400500000100000000000100200000100200000000100200000100200000100000100200300000000000100000100200300400500600700000000000100000100200300400500600700000100000000100200000100200300400000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 12301
#last_grid gridRef13x474 runRef13x474

namespace Ref13x474
def rule := Lift.literal 223 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 152, 155, 156, 158, 166, 168, 169, 170, 178, 180, 181, 182, 186, 188, 191, 194, 195, 198, 201, 202, 203, 205, 211, 212, 214, 221, 222]
def split : Second.Split 11 := ⟨5,0,5,3,9,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xc00000000100200300400500600000100000000100200300400500000100000000000100200000100200000000100200000100200000100000100200300000000000100000100200300400500600700000000000100000100200300400500600700000100000000100200000100200300400000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 152, 155, 156, 158, 166, 168, 169, 170, 178, 180, 181, 182, 186, 188, 191, 194, 195, 198, 201, 202, 203, 205, 211, 212, 214, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 152, 155, 156, 158, 166, 168, 169, 170, 178, 180, 181, 182, 186, 188, 191, 194, 195, 198, 201, 202, 203, 205, 211, 212, 214, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 12301 (start 20) gridRef13x474 := runRef13x474

theorem grid : Lift.gate 224 13 20 frame split 66531
    (Carrier.stop 224 schedule gridRef13x474) = true := by decide +kernel

theorem entered : Lift.Entry rule 66531 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,40,35⟩ 223 20 66531
    (Carrier.stop 224 schedule gridRef13x474) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66531 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66531 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 152, 155, 156, 158, 166, 168, 169, 170, 178, 180, 181, 182, 186, 188, 191, 194, 195, 198, 201, 202, 203, 205, 211, 212, 214, 221, 222]

theorem transferred : RawEntry witness split 66531 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66531 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66531 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66531) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66531+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=66531) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66531 frame ∧
      Highway (fun i => orbit v (66531+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x474
