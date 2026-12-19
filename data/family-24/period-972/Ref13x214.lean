import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x214 207 0xc00d00000000000000100200300400500000100200000000000000100000100200300000000100000000100000000000100000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 2697
#last_grid gridRef13x214 runRef13x214

namespace Ref13x214
def rule := Lift.literal 206 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 187, 189, 190, 191, 192, 195, 201, 202, 203, 204]
def split : Second.Split 11 := ⟨7,2,1,1,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xc00d00000000000000100200300400500000100200000000000000100000100200300000000100000000100000000000100000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 187, 189, 190, 191, 192, 195, 201, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 187, 189, 190, 191, 192, 195, 201, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 2697 (start 11) gridRef13x214 := runRef13x214

theorem grid : Lift.gate 207 19 11 frame split 27180
    (Carrier.stop 207 schedule gridRef13x214) = true := by decide +kernel

theorem entered : Lift.Entry rule 27180 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,32,29⟩ 206 11 27180
    (Carrier.stop 207 schedule gridRef13x214) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27180 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27180 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 187, 189, 190, 191, 192, 195, 201, 202, 203, 204]

theorem transferred : RawEntry witness split 27180 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27180 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27180 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27180) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27180+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27180) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27180 frame ∧
      Highway (fun i => orbit v (27180+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x214
