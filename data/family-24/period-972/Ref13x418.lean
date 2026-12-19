import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x418 237 0xc00d00e00f01000000000100000000100200000000100200000100200300400500000000100200000000100000100200000100200300000000000100200300000000000000100200000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 5356
#last_grid gridRef13x418 runRef13x418

namespace Ref13x418
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 78, 86, 87, 88, 89, 92, 94, 95, 99, 100, 102, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 191, 192, 193, 194, 198, 199, 200, 204, 207, 209, 210, 213, 214, 220, 223, 224, 227, 228, 230, 231]
def split : Second.Split 11 := ⟨3,4,10,5,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-22),.south⟩
def schedule := 0xc00d00e00f01000000000100000000100200000000100200000100200300400500000000100200000000100000100200000100200300000000000100200300000000000000100200000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 86, 87, 88, 89, 92, 94, 95, 99, 100, 102, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 191, 192, 193, 194, 198, 199, 200, 204, 207, 209, 210, 213, 214, 220, 223, 224, 227, 228, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 86, 87, 88, 89, 92, 94, 95, 99, 100, 102, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 191, 192, 193, 194, 198, 199, 200, 204, 207, 209, 210, 213, 214, 220, 223, 224, 227, 228, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 5356 (start 17) gridRef13x418 := runRef13x418

theorem grid : Lift.gate 237 13 17 frame split 55425
    (Carrier.stop 237 schedule gridRef13x418) = true := by decide +kernel

theorem entered : Lift.Entry rule 55425 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-23,45,42⟩ 236 17 55425
    (Carrier.stop 237 schedule gridRef13x418) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55425 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55425 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 86, 87, 88, 89, 92, 94, 95, 99, 100, 102, 104, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 191, 192, 193, 194, 198, 199, 200, 204, 207, 209, 210, 213, 214, 220, 223, 224, 227, 228, 230, 231]

theorem transferred : RawEntry witness split 55425 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55425 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55425 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55425) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55425+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55425) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55425 frame ∧
      Highway (fun i => orbit v (55425+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x418
