import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x243 224 0xc00000100000000000000000000000000000000100000000100200000100200000000100000000000000100200000000000100000000000000100200000000100000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 38 "" 16384 10810
#last_grid gridRef13x243 runRef13x243

namespace Ref13x243
def rule := Lift.literal 223 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 183, 186, 187, 188, 189, 191, 192, 193, 196, 197, 198, 199, 201, 202, 205, 208, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222]
def split : Second.Split 11 := ⟨2,0,3,6,9,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100000000000000000000000000000000100000000100200000100200000000100000000000000100200000000000100000000000000100200000000100000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 183, 186, 187, 188, 189, 191, 192, 193, 196, 197, 198, 199, 201, 202, 205, 208, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 183, 186, 187, 188, 189, 191, 192, 193, 196, 197, 198, 199, 201, 202, 205, 208, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 10810 (start 38) gridRef13x243 := runRef13x243

theorem grid : Lift.gate 224 17 38 frame split 90006
    (Carrier.stop 224 schedule gridRef13x243) = true := by decide +kernel

theorem entered : Lift.Entry rule 90006 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-34,-28,53,47⟩ 223 38 90006
    (Carrier.stop 224 schedule gridRef13x243) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90006 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90006 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 183, 186, 187, 188, 189, 191, 192, 193, 196, 197, 198, 199, 201, 202, 205, 208, 209, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 222]

theorem transferred : RawEntry witness split 90006 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90006 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90006 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90006) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90006+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90006) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90006 frame ∧
      Highway (fun i => orbit v (90006+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x243
