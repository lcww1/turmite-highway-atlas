import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x338 215 0xc00d00000100000000100000100200000000100200000000000000000100200000100200300000000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 8438
#last_grid gridRef13x338 runRef13x338

namespace Ref13x338
def rule := Lift.literal 214 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 189, 193, 196, 197, 198, 199, 200, 203, 204, 207, 209, 210, 212]
def split : Second.Split 11 := ⟨6,1,9,2,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-14),.south⟩
def schedule := 0xc00d00000100000000100000100200000000100200000000000000000100200000100200300000000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 189, 193, 196, 197, 198, 199, 200, 203, 204, 207, 209, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 189, 193, 196, 197, 198, 199, 200, 203, 204, 207, 209, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8438 (start 20) gridRef13x338 := runRef13x338

theorem grid : Lift.gate 215 21 20 frame split 74369
    (Carrier.stop 215 schedule gridRef13x338) = true := by decide +kernel

theorem entered : Lift.Entry rule 74369 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-23,45,44⟩ 214 20 74369
    (Carrier.stop 215 schedule gridRef13x338) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74369 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74369 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 189, 193, 196, 197, 198, 199, 200, 203, 204, 207, 209, 210, 212]

theorem transferred : RawEntry witness split 74369 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74369 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74369 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74369) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74369+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=74369) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74369 frame ∧
      Highway (fun i => orbit v (74369+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x338
