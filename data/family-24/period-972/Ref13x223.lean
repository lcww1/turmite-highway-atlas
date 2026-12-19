import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x223 253 0xc00d00000000000000000100200300000000100200300400500600000000100200000000100200300000000000000100000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 19370
#last_grid gridRef13x223 runRef13x223

namespace Ref13x223
def rule := Lift.literal 252 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 223, 224, 225, 229, 230, 233, 234, 241, 242, 246, 247, 248, 249, 250]
def split : Second.Split 11 := ⟨7,1,4,1,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00d00000000000000000100200300000000100200300400500600000000100200000000100200300000000000000100000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 253 schedule :=
  Lift.checked (k:=252) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 223, 224, 225, 229, 230, 233, 234, 241, 242, 246, 247, 248, 249, 250]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=252) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 223, 224, 225, 229, 230, 233, 234, 241, 242, 246, 247, 248, 249, 250]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 253 schedule 19370 (start 33) gridRef13x223 := runRef13x223

theorem grid : Lift.gate 253 15 33 frame split 138449
    (Carrier.stop 253 schedule gridRef13x223) = true := by decide +kernel

theorem entered : Lift.Entry rule 138449 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-31,59,55⟩ 252 33 138449
    (Carrier.stop 253 schedule gridRef13x223) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 138449 ≤ 252 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 138449 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 223, 224, 225, 229, 230, 233, 234, 241, 242, 246, 247, 248, 249, 250]

theorem transferred : RawEntry witness split 138449 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 138449 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 138449 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=138449) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (138449+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=138449) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 252 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 138449 frame ∧
      Highway (fun i => orbit v (138449+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=252) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x223
