import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x531 260 0xc00d00e00f00000100200300400500000100200000100200300000100200300000000000100200300000100000000100000100200000100200300000000000100000100200000100200300400500000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 15321
#last_grid gridRef13x531 runRef13x531

namespace Ref13x531
def rule := Lift.literal 259 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 236, 237, 238, 242, 246, 249, 255]
def split : Second.Split 11 := ⟨4,5,8,4,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-18),.east⟩
def schedule := 0xc00d00e00f00000100200300400500000100200000100200300000100200300000000000100200300000100000000100000100200000100200300000000000100000100200000100200300400500000000100200300000100200300400500600000000000000000000000100200300000100200300000000100000100200000000100000100200300000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 260 schedule :=
  Lift.checked (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 236, 237, 238, 242, 246, 249, 255]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 236, 237, 238, 242, 246, 249, 255]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 260 schedule 15321 (start 26) gridRef13x531 := runRef13x531

theorem grid : Lift.gate 260 17 26 frame split 128712
    (Carrier.stop 260 schedule gridRef13x531) = true := by decide +kernel

theorem entered : Lift.Entry rule 128712 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-23,46,62⟩ 259 26 128712
    (Carrier.stop 260 schedule gridRef13x531) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128712 ≤ 259 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128712 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 255 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 172, 174, 175, 178, 180, 181, 185, 189, 190, 191, 192, 193, 194, 195, 202, 206, 207, 213, 216, 218, 219, 220, 224, 227, 229, 230, 232, 236, 237, 238, 242, 246, 249, 255]

theorem transferred : RawEntry witness split 128712 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128712 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128712 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=128712) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128712+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=128712) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 259 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128712 frame ∧
      Highway (fun i => orbit v (128712+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=259) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x531
