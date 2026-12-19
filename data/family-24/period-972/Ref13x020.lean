import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x020 267 0xc00d00e00f01001101200000100200300400500600700800900a00b00000100200000000000000000000100000000000000000100000100200300400000000000100000100000100200300400500600000100000000100200000000000100200000100200000100200000100200000100200300000000100000000100200000000000100000000000100000000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 35 "" 16384 13061
#last_grid gridRef13x020 runRef13x020

namespace Ref13x020
def rule := Lift.literal 266 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 171, 172, 173, 174, 176, 177, 178, 180, 181, 182, 185, 186, 188, 189, 193, 196, 199, 202, 205, 206, 207, 210, 211, 213, 220, 222, 224, 225, 226, 231, 233, 234, 235, 236, 237, 239, 240, 241, 242, 243, 244, 247, 259]
def split : Second.Split 11 := ⟨0,1,8,8,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00000100200000000000000000000100000000000000000100000100200300400000000000100000100000100200300400500600000100000000100200000000000100200000100200000100200000100200000100200300000000100000000100200000000000100000000000100000000000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 267 schedule :=
  Lift.checked (k:=266) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 171, 172, 173, 174, 176, 177, 178, 180, 181, 182, 185, 186, 188, 189, 193, 196, 199, 202, 205, 206, 207, 210, 211, 213, 220, 222, 224, 225, 226, 231, 233, 234, 235, 236, 237, 239, 240, 241, 242, 243, 244, 247, 259]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=266) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 171, 172, 173, 174, 176, 177, 178, 180, 181, 182, 185, 186, 188, 189, 193, 196, 199, 202, 205, 206, 207, 210, 211, 213, 220, 222, 224, 225, 226, 231, 233, 234, 235, 236, 237, 239, 240, 241, 242, 243, 244, 247, 259]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 267 schedule 13061 (start 35) gridRef13x020 := runRef13x020

theorem grid : Lift.gate 267 19 35 frame split 110052
    (Carrier.stop 267 schedule gridRef13x020) = true := by decide +kernel

theorem entered : Lift.Entry rule 110052 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-23,51,52⟩ 266 35 110052
    (Carrier.stop 267 schedule gridRef13x020) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110052 ≤ 266 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110052 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 171, 172, 173, 174, 176, 177, 178, 180, 181, 182, 185, 186, 188, 189, 193, 196, 199, 202, 205, 206, 207, 210, 211, 213, 220, 222, 224, 225, 226, 231, 233, 234, 235, 236, 237, 239, 240, 241, 242, 243, 244, 247]

theorem transferred : RawEntry witness split 110052 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110052 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110052 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=110052) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110052+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=110052) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 266 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110052 frame ∧
      Highway (fun i => orbit v (110052+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=266) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x020
