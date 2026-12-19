import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x435 232 0xc00d00000100000100200300000000100000000000000100000100000100000100200300400000000000100200000100200000000000000100000100200300000100000000100000000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 31 "" 16384 14254
#last_grid gridRef13x435 runRef13x435

namespace Ref13x435
def rule := Lift.literal 231 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 201, 204, 205, 206, 211, 213, 215, 217, 218, 219, 220, 222, 223, 227, 229]
def split : Second.Split 11 := ⟨3,6,3,5,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000100000100200300000000100000000000000100000100000100000100200300400000000000100200000100200000000000000100000100200300000100000000100000000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 201, 204, 205, 206, 211, 213, 215, 217, 218, 219, 220, 222, 223, 227, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 201, 204, 205, 206, 211, 213, 215, 217, 218, 219, 220, 222, 223, 227, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 14254 (start 31) gridRef13x435 := runRef13x435

theorem grid : Lift.gate 232 17 31 frame split 105450
    (Carrier.stop 232 schedule gridRef13x435) = true := by decide +kernel

theorem entered : Lift.Entry rule 105450 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-28,46,53⟩ 231 31 105450
    (Carrier.stop 232 schedule gridRef13x435) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105450 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105450 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 201, 204, 205, 206, 211, 213, 215, 217, 218, 219, 220, 222, 223, 227, 229]

theorem transferred : RawEntry witness split 105450 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105450 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105450 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=105450) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105450+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=105450) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105450 frame ∧
      Highway (fun i => orbit v (105450+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x435
