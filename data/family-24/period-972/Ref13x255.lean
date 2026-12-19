import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x255 208 0xc00d00000000100000100000000100200000100200000100000000000000100200000100000100200000100200000100200300000100200300000000100000000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 10950
#last_grid gridRef13x255 runRef13x255

namespace Ref13x255
def rule := Lift.literal 207 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 180, 183, 185, 188, 189, 190, 191, 193, 196, 199, 200, 202, 204, 205]
def split : Second.Split 11 := ⟨2,1,3,6,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000000100000100000000100200000100200000100000000000000100200000100000100200000100200000100200300000100200300000000100000000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 180, 183, 185, 188, 189, 190, 191, 193, 196, 199, 200, 202, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 180, 183, 185, 188, 189, 190, 191, 193, 196, 199, 200, 202, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 10950 (start 30) gridRef13x255 := runRef13x255

theorem grid : Lift.gate 208 15 30 frame split 88290
    (Carrier.stop 208 schedule gridRef13x255) = true := by decide +kernel

theorem entered : Lift.Entry rule 88290 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-26,47,48⟩ 207 30 88290
    (Carrier.stop 208 schedule gridRef13x255) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88290 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88290 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 180, 183, 185, 188, 189, 190, 191, 193, 196, 199, 200, 202, 204, 205]

theorem transferred : RawEntry witness split 88290 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88290 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88290 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88290) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88290+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88290) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88290 frame ∧
      Highway (fun i => orbit v (88290+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x255
