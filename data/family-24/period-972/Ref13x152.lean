import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x152 240 0xc00d00000000000100000100000000000100200300000000100200000000000000000000000100200000000100000000000000100200300400500000000000000100200300000000000100200300400500000000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 15278
#last_grid gridRef13x152 runRef13x152

namespace Ref13x152
def rule := Lift.literal 239 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 185, 191, 192, 193, 197, 198, 199, 200, 206, 207, 208, 209, 211, 212, 215, 216, 217, 218, 219, 220, 221, 224, 225, 229, 230, 231, 233, 235, 236, 237]
def split : Second.Split 11 := ⟨7,7,3,1,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000000000100000100000000000100200300000000100200000000000000000000000100200000000100000000000000100200300400500000000000000100200300000000000100200300400500000000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 185, 191, 192, 193, 197, 198, 199, 200, 206, 207, 208, 209, 211, 212, 215, 216, 217, 218, 219, 220, 221, 224, 225, 229, 230, 231, 233, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=239) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 185, 191, 192, 193, 197, 198, 199, 200, 206, 207, 208, 209, 211, 212, 215, 216, 217, 218, 219, 220, 221, 224, 225, 229, 230, 231, 233, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 15278 (start 33) gridRef13x152 := runRef13x152

theorem grid : Lift.gate 240 19 33 frame split 119386
    (Carrier.stop 240 schedule gridRef13x152) = true := by decide +kernel

theorem entered : Lift.Entry rule 119386 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-30,47,58⟩ 239 33 119386
    (Carrier.stop 240 schedule gridRef13x152) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119386 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119386 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 185, 191, 192, 193, 197, 198, 199, 200, 206, 207, 208, 209, 211, 212, 215, 216, 217, 218, 219, 220, 221, 224, 225, 229, 230, 231, 233, 235, 236, 237]

theorem transferred : RawEntry witness split 119386 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119386 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119386 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=119386) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119386+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=119386) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119386 frame ∧
      Highway (fun i => orbit v (119386+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x152
