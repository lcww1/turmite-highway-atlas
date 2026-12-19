import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x351 220 0xc00000100000000000100200000000000100000000000100200000100200300000100000000000100200000000000100200300000000000100000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 9526
#last_grid gridRef13x351 runRef13x351

namespace Ref13x351
def rule := Lift.literal 219 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 183, 184, 185, 189, 190, 191, 194, 195, 196, 198, 202, 205, 206, 207, 209, 210, 211, 214, 215, 216, 218]
def split : Second.Split 11 := ⟨2,9,3,6,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100000000000100200000000000100000000000100200000100200300000100000000000100200000000000100200300000000000100000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 183, 184, 185, 189, 190, 191, 194, 195, 196, 198, 202, 205, 206, 207, 209, 210, 211, 214, 215, 216, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=219) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 183, 184, 185, 189, 190, 191, 194, 195, 196, 198, 202, 205, 206, 207, 209, 210, 211, 214, 215, 216, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 9526 (start 23) gridRef13x351 := runRef13x351

theorem grid : Lift.gate 220 19 23 frame split 75818
    (Carrier.stop 220 schedule gridRef13x351) = true := by decide +kernel

theorem entered : Lift.Entry rule 75818 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-30,38,49⟩ 219 23 75818
    (Carrier.stop 220 schedule gridRef13x351) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75818 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75818 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 183, 184, 185, 189, 190, 191, 194, 195, 196, 198, 202, 205, 206, 207, 209, 210, 211, 214, 215, 216, 218]

theorem transferred : RawEntry witness split 75818 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75818 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75818 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75818) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75818+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75818) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75818 frame ∧
      Highway (fun i => orbit v (75818+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x351
