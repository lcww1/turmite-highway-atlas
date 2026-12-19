import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x218 231 0xc00000100000000000100200300000100000100000000100000100200000000000100000100200300400500600000100200300400000000100000000100200000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 7319
#last_grid gridRef13x218 runRef13x218

namespace Ref13x218
def rule := Lift.literal 230 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 188, 191, 192, 194, 195, 200, 207, 209, 210, 211, 214, 216, 217, 219, 221, 225, 226, 227, 229]
def split : Second.Split 11 := ⟨1,8,2,7,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xc00000100000000000100200300000100000100000000100000100200000000000100000100200300400500600000100200300400000000100000000100200000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 188, 191, 192, 194, 195, 200, 207, 209, 210, 211, 214, 216, 217, 219, 221, 225, 226, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=230) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 188, 191, 192, 194, 195, 200, 207, 209, 210, 211, 214, 216, 217, 219, 221, 225, 226, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 7319 (start 17) gridRef13x218 := runRef13x218

theorem grid : Lift.gate 231 21 17 frame split 63447
    (Carrier.stop 231 schedule gridRef13x218) = true := by decide +kernel

theorem entered : Lift.Entry rule 63447 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,41,41⟩ 230 17 63447
    (Carrier.stop 231 schedule gridRef13x218) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63447 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63447 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 188, 191, 192, 194, 195, 200, 207, 209, 210, 211, 214, 216, 217, 219, 221, 225, 226, 227, 229]

theorem transferred : RawEntry witness split 63447 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63447 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63447 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63447) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63447+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63447) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63447 frame ∧
      Highway (fun i => orbit v (63447+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x218
