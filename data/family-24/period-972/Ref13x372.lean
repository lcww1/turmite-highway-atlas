import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x372 138 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000100000000000100000000000000000000100000000100200300400500600000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1745
#last_grid gridRef13x372 runRef13x372

namespace Ref13x372
def rule := Lift.literal 137 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 117, 130]
def split : Second.Split 11 := ⟨5,8,11,3,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000100000000000100000000000000000000100000000100200300400500600000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=137) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 1745 (start 11) gridRef13x372 := runRef13x372

theorem grid : Lift.gate 138 13 11 frame split 17287
    (Carrier.stop 138 schedule gridRef13x372) = true := by decide +kernel

theorem entered : Lift.Entry rule 17287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,26,24⟩ 137 11 17287
    (Carrier.stop 138 schedule gridRef13x372) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17287 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104]

theorem transferred : RawEntry witness split 17287 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17287 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17287+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17287 frame ∧
      Highway (fun i => orbit v (17287+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x372
