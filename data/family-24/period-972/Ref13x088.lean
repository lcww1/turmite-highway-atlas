import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x088 260 0xc00000000100000000100200000000100200000000100000100000100000000000100000100000100000100200000100000100000000000100200000000100000100000000100200300400000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 13992
#last_grid gridRef13x088 runRef13x088

namespace Ref13x088
def rule := Lift.literal 259 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 229, 232, 234, 236, 238, 239, 240, 242, 244, 246, 247, 250, 251, 254, 255, 257, 258]
def split : Second.Split 11 := ⟨0,7,4,8,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0xc00000000100000000100200000000100200000000100000100000100000000000100000100000100000100200000100000100000000000100200000000100000100000000100200300400000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 260 schedule :=
  Lift.checked (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 229, 232, 234, 236, 238, 239, 240, 242, 244, 246, 247, 250, 251, 254, 255, 257, 258]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 229, 232, 234, 236, 238, 239, 240, 242, 244, 246, 247, 250, 251, 254, 255, 257, 258]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 260 schedule 13992 (start 19) gridRef13x088 := runRef13x088

theorem grid : Lift.gate 260 17 19 frame split 111176
    (Carrier.stop 260 schedule gridRef13x088) = true := by decide +kernel

theorem entered : Lift.Entry rule 111176 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,53,46⟩ 259 19 111176
    (Carrier.stop 260 schedule gridRef13x088) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111176 ≤ 259 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111176 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 258 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 229, 232, 234, 236, 238, 239, 240, 242, 244, 246, 247, 250, 251, 254, 255, 257, 258]

theorem transferred : RawEntry witness split 111176 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111176 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111176 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111176) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111176+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111176) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 259 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111176 frame ∧
      Highway (fun i => orbit v (111176+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=259) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x088
