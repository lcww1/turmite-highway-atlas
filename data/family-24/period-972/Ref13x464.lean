import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x464 196 0xc00d00e00000000100200000100000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000100000100200300400000000100000100000100200000000100200000100000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 10164
#last_grid gridRef13x464 runRef13x464

namespace Ref13x464
def rule := Lift.literal 195 [11, 24, 37, 50, 63, 75, 77, 79, 80, 82, 85, 86, 89, 91, 93, 94, 99, 101, 102, 117, 130, 143, 156, 169, 181, 183, 185, 186, 188, 191, 192]
def split : Second.Split 11 := ⟨3,8,8,5,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(33,-7),.east⟩
def schedule := 0xc00d00e00000000100200000100000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000100000100200300400000000100000100000100200000000100200000100000000100000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 80, 82, 85, 86, 89, 91, 93, 94, 99, 101, 102, 117, 130, 143, 156, 169, 181, 183, 185, 186, 188, 191, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=195) (rs:=[11, 24, 37, 50, 63, 75, 77, 79, 80, 82, 85, 86, 89, 91, 93, 94, 99, 101, 102, 117, 130, 143, 156, 169, 181, 183, 185, 186, 188, 191, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 10164 (start 21) gridRef13x464 := runRef13x464

theorem grid : Lift.gate 196 15 21 frame split 88770
    (Carrier.stop 196 schedule gridRef13x464) = true := by decide +kernel

theorem entered : Lift.Entry rule 88770 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-10,52,43⟩ 195 21 88770
    (Carrier.stop 196 schedule gridRef13x464) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88770 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88770 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 79, 80, 82, 85, 86, 89, 91, 93, 94, 99, 101, 102]

theorem transferred : RawEntry witness split 88770 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88770 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88770 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88770) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88770+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=88770) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88770 frame ∧
      Highway (fun i => orbit v (88770+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x464
