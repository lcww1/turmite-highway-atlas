import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x153 212 0xc00d00e00000000000000000000100000100000000100000000100000100000100000000000100000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000000000000000100000100000000100000000100000100000100000000000100000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 10009
#last_grid gridRef13x153 runRef13x153

namespace Ref13x153
def rule := Lift.literal 211 [11, 24, 37, 50, 63, 75, 76, 77, 79, 81, 82, 83, 85, 87, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 185, 187, 188, 189, 191, 193, 195, 196, 198, 199, 201, 203, 204, 205, 206, 207, 208]
def split : Second.Split 11 := ⟨7,7,2,1,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-9),.south⟩
def schedule := 0xc00d00e00000000000000000000100000100000000100000000100000100000100000000000100000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000000000000000100000100000000100000000100000100000100000000000100000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 81, 82, 83, 85, 87, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 185, 187, 188, 189, 191, 193, 195, 196, 198, 199, 201, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=211) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 81, 82, 83, 85, 87, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 185, 187, 188, 189, 191, 193, 195, 196, 198, 199, 201, 203, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 10009 (start 23) gridRef13x153 := runRef13x153

theorem grid : Lift.gate 212 29 23 frame split 72515
    (Carrier.stop 212 schedule gridRef13x153) = true := by decide +kernel

theorem entered : Lift.Entry rule 72515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-26,53,44⟩ 211 23 72515
    (Carrier.stop 212 schedule gridRef13x153) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72515 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [11, 24, 37, 50, 63, 75, 76, 77, 79, 81, 82, 83, 85, 87, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 182, 183, 185, 187, 188, 189, 191, 193, 195, 196, 198, 199, 201, 203, 204, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 72515 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72515 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72515+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=72515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72515 frame ∧
      Highway (fun i => orbit v (72515+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x153
