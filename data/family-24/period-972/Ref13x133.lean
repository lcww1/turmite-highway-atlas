import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x133 225 0xc00000100000100000100200000000100200000000100200000100000100000000100200300000000100000000100000100000000100200300400000000000000100000000100000000000100000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 2334
#last_grid gridRef13x133 runRef13x133

namespace Ref13x133
def rule := Lift.literal 224 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 184, 185, 190, 191, 193, 195, 196, 198, 199, 203, 204, 206, 208, 211, 212, 215, 216, 219, 221, 223]
def split : Second.Split 11 := ⟨7,8,10,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00000100000100000100200000000100200000000100200000100000100000000100200300000000100000000100000100000000100200300400000000000000100000000100000000000100000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 184, 185, 190, 191, 193, 195, 196, 198, 199, 203, 204, 206, 208, 211, 212, 215, 216, 219, 221, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 184, 185, 190, 191, 193, 195, 196, 198, 199, 203, 204, 206, 208, 211, 212, 215, 216, 219, 221, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 2334 (start 11) gridRef13x133 := runRef13x133

theorem grid : Lift.gate 225 20 11 frame split 23650
    (Carrier.stop 225 schedule gridRef13x133) = true := by decide +kernel

theorem entered : Lift.Entry rule 23650 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,26⟩ 224 11 23650
    (Carrier.stop 225 schedule gridRef13x133) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23650 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23650 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 156, 169, 170, 171, 172, 173, 175, 176, 177, 179, 180, 182, 183, 184, 185, 190, 191, 193, 195, 196, 198, 199, 203, 204, 206, 208, 211, 212, 215, 216, 219, 221, 223]

theorem transferred : RawEntry witness split 23650 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23650 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23650 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23650) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23650+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23650) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23650 frame ∧
      Highway (fun i => orbit v (23650+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x133
