import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x203 188 0xc00000100000100000100200300000100000100200300000000100200300400500600700000000100200000000100200300400000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000000100200000000000100200000000000100000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 6919
#last_grid gridRef13x203 runRef13x203

namespace Ref13x203
def rule := Lift.literal 187 [11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 153, 158, 159, 162, 163, 171, 172, 176, 178, 182, 184, 186]
def split : Second.Split 11 := ⟨1,6,11,7,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,-17),.south⟩
def schedule := 0xc00000100000100000100200300000100000100200300000000100200300400500600700000000100200000000100200300400000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000000100200000000000100200000000000100000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 153, 158, 159, 162, 163, 171, 172, 176, 178, 182, 184, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=187) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 153, 158, 159, 162, 163, 171, 172, 176, 178, 182, 184, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 6919 (start 20) gridRef13x203 := runRef13x203

theorem grid : Lift.gate 188 13 20 frame split 63799
    (Carrier.stop 188 schedule gridRef13x203) = true := by decide +kernel

theorem entered : Lift.Entry rule 63799 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,38,43⟩ 187 20 63799
    (Carrier.stop 188 schedule gridRef13x203) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63799 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63799 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [11, 24, 37, 50, 63, 76, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 94, 97, 99, 102, 104, 105, 117, 130, 143, 153, 158, 159, 162, 163, 171, 172, 176, 178, 182, 184, 186]

theorem transferred : RawEntry witness split 63799 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63799 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63799 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63799) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63799+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63799) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63799 frame ∧
      Highway (fun i => orbit v (63799+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x203
