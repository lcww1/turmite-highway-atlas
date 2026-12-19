import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x092 197 0xc00000000000000000100200000000100000100200000000000100000100200000000000100200000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 8081
#last_grid gridRef13x092 runRef13x092

namespace Ref13x092
def rule := Lift.literal 196 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 175, 178, 180, 181, 182, 185, 187, 188, 191, 192, 193, 194, 195]
def split : Second.Split 11 := ⟨0,7,8,8,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00000000000000000100200000000100000100200000000000100000100200000000000100200000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 175, 178, 180, 181, 182, 185, 187, 188, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 175, 178, 180, 181, 182, 185, 187, 188, 191, 192, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 8081 (start 24) gridRef13x092 := runRef13x092

theorem grid : Lift.gate 197 15 24 frame split 75800
    (Carrier.stop 197 schedule gridRef13x092) = true := by decide +kernel

theorem entered : Lift.Entry rule 75800 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-19,41,46⟩ 196 24 75800
    (Carrier.stop 197 schedule gridRef13x092) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75800 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75800 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 175, 178, 180, 181, 182, 185, 187, 188, 191, 192, 193, 194, 195]

theorem transferred : RawEntry witness split 75800 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75800 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75800 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75800) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75800+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75800) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75800 frame ∧
      Highway (fun i => orbit v (75800+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x092
