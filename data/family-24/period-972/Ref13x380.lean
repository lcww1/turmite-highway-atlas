import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x380 237 0xc00d00000100000100200000000100000000100000100200000100000100000000000000000000100200300000000000000000000100000000100200300400000000000100200300000000000000100200000100200300000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100200300400500000000100000100200000100000000000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 35 "" 16384 13297
#last_grid gridRef13x380 runRef13x380

namespace Ref13x380
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 178, 182, 185, 186, 187, 188, 192, 193, 194, 199, 200, 202, 203, 204, 205, 206, 207, 211, 212, 213, 214, 215, 216, 218, 220, 223, 225, 226, 228, 229, 232, 234]
def split : Second.Split 11 := ⟨3,1,8,5,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-7),.south⟩
def schedule := 0xc00d00000100000100200000000100000000100000100200000100000100000000000000000000100200300000000000000000000100000000100200300400000000000100200300000000000000100200000100200300000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100200000100200300400500000000100000100200000100000000000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 178, 182, 185, 186, 187, 188, 192, 193, 194, 199, 200, 202, 203, 204, 205, 206, 207, 211, 212, 213, 214, 215, 216, 218, 220, 223, 225, 226, 228, 229, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 178, 182, 185, 186, 187, 188, 192, 193, 194, 199, 200, 202, 203, 204, 205, 206, 207, 211, 212, 213, 214, 215, 216, 218, 220, 223, 225, 226, 228, 229, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 13297 (start 35) gridRef13x380 := runRef13x380

theorem grid : Lift.gate 237 25 35 frame split 106835
    (Carrier.stop 237 schedule gridRef13x380) = true := by decide +kernel

theorem entered : Lift.Entry rule 106835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-20,56,41⟩ 236 35 106835
    (Carrier.stop 237 schedule gridRef13x380) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106835 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 83, 84, 86, 89, 91, 92, 98, 101, 104, 105, 117, 130, 143, 156, 169, 178, 182, 185, 186, 187, 188, 192, 193, 194, 199, 200, 202, 203, 204, 205, 206, 207, 211, 212, 213, 214, 215, 216, 218, 220, 223, 225, 226, 228, 229, 232, 234]

theorem transferred : RawEntry witness split 106835 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106835 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=106835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106835+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=106835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106835 frame ∧
      Highway (fun i => orbit v (106835+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x380
