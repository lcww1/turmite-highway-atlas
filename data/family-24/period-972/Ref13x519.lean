import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x519 242 0xc00000100200000100200000000100000100200300000100200000000100200000100200000100000100200000100000100000100000000100200300000000000100200000100000000100200000100000000000100000000100200000000100000000000100000000100200300400500600700000100000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 7452
#last_grid gridRef13x519 runRef13x519

namespace Ref13x519
def rule := Lift.literal 241 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 217, 220, 223, 224, 227, 231, 233, 234, 237, 240]
def split : Second.Split 11 := ⟨4,3,3,4,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-13),.east⟩
def schedule := 0xc00000100200000100200000000100000100200300000100200000000100200000100200000100000100200000100000100000100000000100200300000000000100200000100000000100200000100000000000100000000100200000000100000000000100000000100200300400500600700000100000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 217, 220, 223, 224, 227, 231, 233, 234, 237, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=241) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 217, 220, 223, 224, 227, 231, 233, 234, 237, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 7452 (start 26) gridRef13x519 := runRef13x519

theorem grid : Lift.gate 242 20 26 frame split 64118
    (Carrier.stop 242 schedule gridRef13x519) = true := by decide +kernel

theorem entered : Lift.Entry rule 64118 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-21,39,42⟩ 241 26 64118
    (Carrier.stop 242 schedule gridRef13x519) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64118 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64118 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 217, 220, 223, 224, 227, 231, 233, 234, 237, 240]

theorem transferred : RawEntry witness split 64118 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64118 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64118 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=64118) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64118+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=64118) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64118 frame ∧
      Highway (fun i => orbit v (64118+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x519
