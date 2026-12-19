import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x291 234 0xc00000100000100200300400000100200000000100000100000100000100200300000100200300000100200300400500000000100000000000100000000100000100000100200000000100200000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 37 "" 16384 15644
#last_grid gridRef13x291 runRef13x291

namespace Ref13x291
def rule := Lift.literal 233 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 185, 186, 189, 191, 193, 194, 196, 197, 198, 200, 201, 207, 211, 215, 217, 219, 221, 222, 225, 230, 232]
def split : Second.Split 11 := ⟨2,4,3,6,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100000100200300400000100200000000100000100000100000100200300000100200300000100200300400500000000100000000000100000000100000100000100200000000100200000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 185, 186, 189, 191, 193, 194, 196, 197, 198, 200, 201, 207, 211, 215, 217, 219, 221, 222, 225, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 185, 186, 189, 191, 193, 194, 196, 197, 198, 200, 201, 207, 211, 215, 217, 219, 221, 222, 225, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 15644 (start 37) gridRef13x291 := runRef13x291

theorem grid : Lift.gate 234 15 37 frame split 125362
    (Carrier.stop 234 schedule gridRef13x291) = true := by decide +kernel

theorem entered : Lift.Entry rule 125362 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-33,-26,55,51⟩ 233 37 125362
    (Carrier.stop 234 schedule gridRef13x291) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125362 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125362 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 185, 186, 189, 191, 193, 194, 196, 197, 198, 200, 201, 207, 211, 215, 217, 219, 221, 222, 225, 230, 232]

theorem transferred : RawEntry witness split 125362 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125362 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125362 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125362) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125362+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125362) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125362 frame ∧
      Highway (fun i => orbit v (125362+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x291
