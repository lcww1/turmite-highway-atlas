import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x190 217 0xc00d00000000100200300000100000100200000000100000000100000100200300000000100000000100200300000100000000000100200300000000000100000100000000000100200000000000000100000100000000100000100000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 4633
#last_grid gridRef13x190 runRef13x190

namespace Ref13x190
def rule := Lift.literal 216 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 155, 157, 159, 160, 162, 164, 165, 166, 167, 170, 171, 172, 174, 176, 177, 178, 182, 183, 184, 186, 190, 191, 193, 194, 198, 200, 201, 203, 204, 207, 209, 213, 214]
def split : Second.Split 11 := ⟨7,4,1,1,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xc00d00000000100200300000100000100200000000100000000100000100200300000000100000000100200300000100000000000100200300000000000100000100000000000100200000000000000100000100000000100000100000100200300000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 155, 157, 159, 160, 162, 164, 165, 166, 167, 170, 171, 172, 174, 176, 177, 178, 182, 183, 184, 186, 190, 191, 193, 194, 198, 200, 201, 203, 204, 207, 209, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=216) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 155, 157, 159, 160, 162, 164, 165, 166, 167, 170, 171, 172, 174, 176, 177, 178, 182, 183, 184, 186, 190, 191, 193, 194, 198, 200, 201, 203, 204, 207, 209, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 4633 (start 15) gridRef13x190 := runRef13x190

theorem grid : Lift.gate 217 28 15 frame split 43984
    (Carrier.stop 217 schedule gridRef13x190) = true := by decide +kernel

theorem entered : Lift.Entry rule 43984 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-22,35,37⟩ 216 15 43984
    (Carrier.stop 217 schedule gridRef13x190) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43984 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43984 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 155, 157, 159, 160, 162, 164, 165, 166, 167, 170, 171, 172, 174, 176, 177, 178, 182, 183, 184, 186, 190, 191, 193, 194, 198, 200, 201, 203, 204, 207, 209, 213, 214]

theorem transferred : RawEntry witness split 43984 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43984 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43984 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43984) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43984+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43984) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43984 frame ∧
      Highway (fun i => orbit v (43984+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x190
