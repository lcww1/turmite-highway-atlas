import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x500 249 0xc00000100200300000000000000000100000100200000100000100000000100000100200000100200300000000000100000100200000100200300400500000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 11470
#last_grid gridRef13x500 runRef13x500

namespace Ref13x500
def rule := Lift.literal 248 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 234, 237, 239, 240, 241, 242, 243, 247]
def split : Second.Split 11 := ⟨4,8,3,4,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00000100200300000000000000000100000100200000100000100000000100000100200000100200300000000000100000100200000100200300400500000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 234, 237, 239, 240, 241, 242, 243, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=248) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 234, 237, 239, 240, 241, 242, 243, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 11470 (start 26) gridRef13x500 := runRef13x500

theorem grid : Lift.gate 249 15 26 frame split 98546
    (Carrier.stop 249 schedule gridRef13x500) = true := by decide +kernel

theorem entered : Lift.Entry rule 98546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,44,51⟩ 248 26 98546
    (Carrier.stop 249 schedule gridRef13x500) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98546 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98546 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 234, 237, 239, 240, 241, 242, 243, 247]

theorem transferred : RawEntry witness split 98546 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98546 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98546 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98546) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98546+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=98546) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98546 frame ∧
      Highway (fun i => orbit v (98546+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x500
