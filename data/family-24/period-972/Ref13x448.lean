import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x448 232 0xc00d00000000100200000000000100000000000000000100000000000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 17102
#last_grid gridRef13x448 runRef13x448

namespace Ref13x448
def rule := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 217, 218, 219, 220, 221, 223, 224, 225, 228, 229]
def split : Second.Split 11 := ⟨3,7,4,5,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00d00000000100200000000000100000000000000000100000000000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 217, 218, 219, 220, 221, 223, 224, 225, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 217, 218, 219, 220, 221, 223, 224, 225, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 17102 (start 33) gridRef13x448 := runRef13x448

theorem grid : Lift.gate 232 15 33 frame split 125865
    (Carrier.stop 232 schedule gridRef13x448) = true := by decide +kernel

theorem entered : Lift.Entry rule 125865 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-31,59,54⟩ 231 33 125865
    (Carrier.stop 232 schedule gridRef13x448) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125865 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125865 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 217, 218, 219, 220, 221, 223, 224, 225, 228, 229]

theorem transferred : RawEntry witness split 125865 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125865 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125865 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125865) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125865+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125865) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125865 frame ∧
      Highway (fun i => orbit v (125865+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x448
