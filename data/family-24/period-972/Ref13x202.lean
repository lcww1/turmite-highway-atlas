import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x202 206 0xc00000100000100200300400500000100200300400500600700800000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100000000000100000100200300400500000100200300400500600700800000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 10583
#last_grid gridRef13x202 runRef13x202

namespace Ref13x202
def rule := Lift.literal 205 [11, 24, 37, 50, 63, 77, 78, 79, 80, 81, 90, 96, 98, 99, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 187, 196, 202, 204]
def split : Second.Split 11 := ⟨1,6,10,7,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,0),.north⟩
def schedule := 0xc00000100000100200300400500000100200300400500600700800000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100000000000100000100200300400500000100200300400500600700800000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[11, 24, 37, 50, 63, 77, 78, 79, 80, 81, 90, 96, 98, 99, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 187, 196, 202, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=205) (rs:=[11, 24, 37, 50, 63, 77, 78, 79, 80, 81, 90, 96, 98, 99, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 187, 196, 202, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 10583 (start 25) gridRef13x202 := runRef13x202

theorem grid : Lift.gate 206 44 25 frame split 98605
    (Carrier.stop 206 schedule gridRef13x202) = true := by decide +kernel

theorem entered : Lift.Entry rule 98605 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,50,54⟩ 205 25 98605
    (Carrier.stop 206 schedule gridRef13x202) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98605 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98605 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 78, 79, 80, 81, 90, 96, 98, 99, 100, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 98605 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98605 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98605 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98605) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98605+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98605) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98605 frame ∧
      Highway (fun i => orbit v (98605+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x202
