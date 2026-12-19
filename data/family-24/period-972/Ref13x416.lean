import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x416 253 0xc00d00e00000100000000100200000000100000100200300400000000000100200000000100200000100200300000100200000100200000000100000000100000100200300000100200300400500600000100000000100200000100200000100000000100200300000000000000000100000100000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 32 "" 16384 13697
#last_grid gridRef13x416 runRef13x416

namespace Ref13x416
def rule := Lift.literal 252 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 196, 197, 199, 206, 210, 212, 213, 215, 216, 219, 222, 226, 229, 230, 233, 234, 235, 240, 242, 243, 246, 247, 249]
def split : Second.Split 11 := ⟨3,4,8,5,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00e00000100000000100200000000100000100200300400000000000100200000000100200000100200300000100200000100200000000100000000100000100200300000100200300400500600000100000000100200000100200000100000000100200300000000000000000100000100000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 253 schedule :=
  Lift.checked (k:=252) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 196, 197, 199, 206, 210, 212, 213, 215, 216, 219, 222, 226, 229, 230, 233, 234, 235, 240, 242, 243, 246, 247, 249]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=252) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 196, 197, 199, 206, 210, 212, 213, 215, 216, 219, 222, 226, 229, 230, 233, 234, 235, 240, 242, 243, 246, 247, 249]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 253 schedule 13697 (start 32) gridRef13x416 := runRef13x416

theorem grid : Lift.gate 253 21 32 frame split 119240
    (Carrier.stop 253 schedule gridRef13x416) = true := by decide +kernel

theorem entered : Lift.Entry rule 119240 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-25,52,52⟩ 252 32 119240
    (Carrier.stop 253 schedule gridRef13x416) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119240 ≤ 252 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119240 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 249 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 196, 197, 199, 206, 210, 212, 213, 215, 216, 219, 222, 226, 229, 230, 233, 234, 235, 240, 242, 243, 246, 247, 249]

theorem transferred : RawEntry witness split 119240 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119240 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119240 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=119240) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119240+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=119240) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 252 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119240 frame ∧
      Highway (fun i => orbit v (119240+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=252) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x416
