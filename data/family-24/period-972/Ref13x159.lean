import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x159 224 0xc00d00e00000100200300000000100200000000000100200000000000100000100000100000100200000100000000000100000100000100000000000100200300000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 15630
#last_grid gridRef13x159 runRef13x159

namespace Ref13x159
def rule := Lift.literal 223 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 185, 186, 188, 190, 192, 193, 194, 196, 199, 201, 203, 205, 206, 207, 210, 211, 212, 215, 216, 220]
def split : Second.Split 11 := ⟨1,3,3,7,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00e00000100200300000000100200000000000100200000000000100000100000100000100200000100000000000100000100000100000000000100200300000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 185, 186, 188, 190, 192, 193, 194, 196, 199, 201, 203, 205, 206, 207, 210, 211, 212, 215, 216, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=223) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 185, 186, 188, 190, 192, 193, 194, 196, 199, 201, 203, 205, 206, 207, 210, 211, 212, 215, 216, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 15630 (start 28) gridRef13x159 := runRef13x159

theorem grid : Lift.gate 224 18 28 frame split 116614
    (Carrier.stop 224 schedule gridRef13x159) = true := by decide +kernel

theorem entered : Lift.Entry rule 116614 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-29,43,58⟩ 223 28 116614
    (Carrier.stop 224 schedule gridRef13x159) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 116614 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 116614 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 184, 185, 186, 188, 190, 192, 193, 194, 196, 199, 201, 203, 205, 206, 207, 210, 211, 212, 215, 216, 220]

theorem transferred : RawEntry witness split 116614 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 116614 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 116614 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=116614) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (116614+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=116614) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 116614 frame ∧
      Highway (fun i => orbit v (116614+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x159
