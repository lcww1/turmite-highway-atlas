import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x183 233 0xc00d00000000100000100200300000100200300400000000000000100200300400000000100200300400000000100200300000100000000100200300000100200300400000100200000100200300000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 15570
#last_grid gridRef13x183 runRef13x183

namespace Ref13x183
def rule := Lift.literal 232 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 187, 192, 196, 197, 199, 203, 204, 209, 210, 215, 216, 217, 218, 223, 227, 229, 230]
def split : Second.Split 11 := ⟨1,5,3,7,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000000100000100200300000100200300400000000000000100200300400000000100200300400000000100200300000100000000100200300000100200300400000100200000100200300000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 187, 192, 196, 197, 199, 203, 204, 209, 210, 215, 216, 217, 218, 223, 227, 229, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=232) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 187, 192, 196, 197, 199, 203, 204, 209, 210, 215, 216, 217, 218, 223, 227, 229, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 15570 (start 29) gridRef13x183 := runRef13x183

theorem grid : Lift.gate 233 16 29 frame split 121762
    (Carrier.stop 233 schedule gridRef13x183) = true := by decide +kernel

theorem entered : Lift.Entry rule 121762 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-27,51,55⟩ 232 29 121762
    (Carrier.stop 233 schedule gridRef13x183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121762 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121762 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 187, 192, 196, 197, 199, 203, 204, 209, 210, 215, 216, 217, 218, 223, 227, 229, 230]

theorem transferred : RawEntry witness split 121762 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121762 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121762 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=121762) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121762+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=121762) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121762 frame ∧
      Highway (fun i => orbit v (121762+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x183
