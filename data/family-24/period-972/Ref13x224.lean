import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x224 260 0xc00000000100000000000000100200000000000100000000000100000100200300400000000000100000100200300000100000100200000000100000100000100200300000000100000000100200000100000000000000100000100000000000100200000100000000100000000100000100000000100200300400500600700000000100200000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 31 "" 16384 15754
#last_grid gridRef13x224 runRef13x224

namespace Ref13x224
def rule := Lift.literal 259 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 182, 183, 185, 187, 188, 190, 191, 193, 196, 197, 198, 200, 202, 203, 204, 205, 207, 210, 211, 213, 214, 218, 220, 222, 223, 226, 228, 232, 234, 235, 236, 241, 243, 244, 245, 247, 248, 249, 252, 253, 254, 255, 257, 258]
def split : Second.Split 11 := ⟨7,1,3,1,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-19),.east⟩
def schedule := 0xc00000000100000000000000100200000000000100000000000100000100200300400000000000100000100200300000100000100200000000100000100000100200300000000100000000100200000100000000000000100000100000000000100200000100000000100000000100000100000000100200300400500600700000000100200000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 260 schedule :=
  Lift.checked (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 182, 183, 185, 187, 188, 190, 191, 193, 196, 197, 198, 200, 202, 203, 204, 205, 207, 210, 211, 213, 214, 218, 220, 222, 223, 226, 228, 232, 234, 235, 236, 241, 243, 244, 245, 247, 248, 249, 252, 253, 254, 255, 257, 258]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=259) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 182, 183, 185, 187, 188, 190, 191, 193, 196, 197, 198, 200, 202, 203, 204, 205, 207, 210, 211, 213, 214, 218, 220, 222, 223, 226, 228, 232, 234, 235, 236, 241, 243, 244, 245, 247, 248, 249, 252, 253, 254, 255, 257, 258]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 260 schedule 15754 (start 31) gridRef13x224 := runRef13x224

theorem grid : Lift.gate 260 18 31 frame split 129494
    (Carrier.stop 260 schedule gridRef13x224) = true := by decide +kernel

theorem entered : Lift.Entry rule 129494 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-25,50,55⟩ 259 31 129494
    (Carrier.stop 260 schedule gridRef13x224) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 129494 ≤ 259 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 129494 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 258 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 173, 174, 182, 183, 185, 187, 188, 190, 191, 193, 196, 197, 198, 200, 202, 203, 204, 205, 207, 210, 211, 213, 214, 218, 220, 222, 223, 226, 228, 232, 234, 235, 236, 241, 243, 244, 245, 247, 248, 249, 252, 253, 254, 255, 257, 258]

theorem transferred : RawEntry witness split 129494 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 129494 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 129494 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=129494) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (129494+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=129494) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 259 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 129494 frame ∧
      Highway (fun i => orbit v (129494+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=259) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x224
