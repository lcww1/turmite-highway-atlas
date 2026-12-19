import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x487 262 0xc00000000000100200000100000100200300000100000000100000100000100200300000000000000000100200300000000000000100200300000100000000100000000100000100000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 35 "" 16384 21132
#last_grid gridRef13x487 runRef13x487

namespace Ref13x487
def rule := Lift.literal 261 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 215, 217, 218, 220, 221, 223, 227, 228, 229, 230, 234, 235, 236, 237, 238, 242, 244, 246, 247, 249, 253, 255, 258, 259, 260]
def split : Second.Split 11 := ⟨4,9,4,4,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00000000000100200000100000100200300000100000000100000100000100200300000000000000000100200300000000000000100200300000100000000100000000100000100000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 262 schedule :=
  Lift.checked (k:=261) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 215, 217, 218, 220, 221, 223, 227, 228, 229, 230, 234, 235, 236, 237, 238, 242, 244, 246, 247, 249, 253, 255, 258, 259, 260]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=261) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 215, 217, 218, 220, 221, 223, 227, 228, 229, 230, 234, 235, 236, 237, 238, 242, 244, 246, 247, 249, 253, 255, 258, 259, 260]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 262 schedule 21132 (start 35) gridRef13x487 := runRef13x487

theorem grid : Lift.gate 262 15 35 frame split 148553
    (Carrier.stop 262 schedule gridRef13x487) = true := by decide +kernel

theorem entered : Lift.Entry rule 148553 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-31,61,55⟩ 261 35 148553
    (Carrier.stop 262 schedule gridRef13x487) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 148553 ≤ 261 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 148553 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 260 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 215, 217, 218, 220, 221, 223, 227, 228, 229, 230, 234, 235, 236, 237, 238, 242, 244, 246, 247, 249, 253, 255, 258, 259, 260]

theorem transferred : RawEntry witness split 148553 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 148553 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 148553 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=148553) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (148553+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=148553) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 261 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 148553 frame ∧
      Highway (fun i => orbit v (148553+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=261) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x487
