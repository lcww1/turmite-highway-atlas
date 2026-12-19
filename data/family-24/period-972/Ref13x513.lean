import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x513 237 0xc00000100200300000100200000100000100000100200300400000100200300400000000000100000000100200000000000100200000100200000100200000000000100200300000000100200000100200000100200300400500000000100000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 14757
#last_grid gridRef13x513 runRef13x513

namespace Ref13x513
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 175, 176, 182, 185, 188, 189, 193, 194, 195, 198, 201, 204, 205, 206, 209, 210, 212, 213, 214, 219, 224, 226, 228, 231, 235]
def split : Second.Split 11 := ⟨4,7,2,4,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xc00000100200300000100200000100000100000100200300400000100200300400000000000100000000100200000000000100200000100200000100200000000000100200300000000100200000100200000100200300400500000000100000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 175, 176, 182, 185, 188, 189, 193, 194, 195, 198, 201, 204, 205, 206, 209, 210, 212, 213, 214, 219, 224, 226, 228, 231, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 175, 176, 182, 185, 188, 189, 193, 194, 195, 198, 201, 204, 205, 206, 209, 210, 212, 213, 214, 219, 224, 226, 228, 231, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14757 (start 26) gridRef13x513 := runRef13x513

theorem grid : Lift.gate 237 19 26 frame split 118015
    (Carrier.stop 237 schedule gridRef13x513) = true := by decide +kernel

theorem entered : Lift.Entry rule 118015 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-22,52,50⟩ 236 26 118015
    (Carrier.stop 237 schedule gridRef13x513) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118015 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118015 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 173, 175, 176, 182, 185, 188, 189, 193, 194, 195, 198, 201, 204, 205, 206, 209, 210, 212, 213, 214, 219, 224, 226, 228, 231, 235]

theorem transferred : RawEntry witness split 118015 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118015 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118015 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118015) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118015+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118015) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118015 frame ∧
      Highway (fun i => orbit v (118015+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x513
