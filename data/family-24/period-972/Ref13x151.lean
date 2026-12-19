import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x151 233 0xc00d00e00000100000000100000100200300000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 34 "" 16384 19984
#last_grid gridRef13x151 runRef13x151

namespace Ref13x151
def rule := Lift.literal 232 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 224, 226, 227, 229]
def split : Second.Split 11 := ⟨7,7,4,1,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00d00e00000100000000100000100200300000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 224, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=232) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 224, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 19984 (start 34) gridRef13x151 := runRef13x151

theorem grid : Lift.gate 233 15 34 frame split 143881
    (Carrier.stop 233 schedule gridRef13x151) = true := by decide +kernel

theorem entered : Lift.Entry rule 143881 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-31,60,55⟩ 232 34 143881
    (Carrier.stop 233 schedule gridRef13x151) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 143881 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 143881 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 224, 226, 227, 229]

theorem transferred : RawEntry witness split 143881 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 143881 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 143881 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=143881) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (143881+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=143881) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 143881 frame ∧
      Highway (fun i => orbit v (143881+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x151
