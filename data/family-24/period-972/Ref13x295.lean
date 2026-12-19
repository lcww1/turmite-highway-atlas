import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x295 266 0xc00d00000100200000100200300000000100200300000100200000000100000100000100000000000000100000100000100000100200300000000100000000000100200000000100000100000000100200300400000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 16433
#last_grid gridRef13x295 runRef13x295

namespace Ref13x295
def rule := Lift.literal 265 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 228, 232, 234, 236, 238, 239, 240, 241, 243, 245, 247, 248, 251, 255, 256, 260, 263]
def split : Second.Split 11 := ⟨2,4,7,6,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00000100200000100200300000000100200300000100200000000100000100000100000000000000100000100000100000100200300000000100000000000100200000000100000100000000100200300400000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 266 schedule :=
  Lift.checked (k:=265) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 228, 232, 234, 236, 238, 239, 240, 241, 243, 245, 247, 248, 251, 255, 256, 260, 263]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=265) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 228, 232, 234, 236, 238, 239, 240, 241, 243, 245, 247, 248, 251, 255, 256, 260, 263]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 266 schedule 16433 (start 24) gridRef13x295 := runRef13x295

theorem grid : Lift.gate 266 25 24 frame split 125954
    (Carrier.stop 266 schedule gridRef13x295) = true := by decide +kernel

theorem entered : Lift.Entry rule 125954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,50,53⟩ 265 24 125954
    (Carrier.stop 266 schedule gridRef13x295) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125954 ≤ 265 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 263 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 214, 215, 217, 219, 220, 223, 224, 225, 227, 228, 232, 234, 236, 238, 239, 240, 241, 243, 245, 247, 248, 251, 255, 256, 260, 263]

theorem transferred : RawEntry witness split 125954 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125954 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125954+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 265 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125954 frame ∧
      Highway (fun i => orbit v (125954+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=265) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x295
