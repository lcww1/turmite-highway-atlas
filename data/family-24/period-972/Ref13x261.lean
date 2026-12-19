import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x261 251 0xc00d00e00f01001101200000100000100000100200000100000100200300000000000100000000000000100000000000000100200000000000100000100000000100000000000000000000000100000000000100000100200300400000100000100200000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 11905
#last_grid gridRef13x261 runRef13x261

namespace Ref13x261
def rule := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 183, 184, 187, 189, 194, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 208, 209, 211, 213, 214, 215, 218, 219, 220, 221, 223, 224, 225, 226, 228, 229, 230, 234, 236, 239, 241, 243]
def split : Second.Split 11 := ⟨6,8,2,2,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xc00d00e00f01001101200000100000100000100200000100000100200300000000000100000000000000100000000000000100200000000000100000100000000100000000000000000000000100000000000100000100200300400000100000100200000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100000100000100000100000100200000000000100200300400500000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 183, 184, 187, 189, 194, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 208, 209, 211, 213, 214, 215, 218, 219, 220, 221, 223, 224, 225, 226, 228, 229, 230, 234, 236, 239, 241, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 183, 184, 187, 189, 194, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 208, 209, 211, 213, 214, 215, 218, 219, 220, 221, 223, 224, 225, 226, 228, 229, 230, 234, 236, 239, 241, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 11905 (start 17) gridRef13x261 := runRef13x261

theorem grid : Lift.gate 251 26 17 frame split 93639
    (Carrier.stop 251 schedule gridRef13x261) = true := by decide +kernel

theorem entered : Lift.Entry rule 93639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,44,46⟩ 250 17 93639
    (Carrier.stop 251 schedule gridRef13x261) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93639 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [11, 24, 37, 50, 63, 75, 76, 77, 82, 88, 89, 90, 93, 95, 97, 99, 101, 102, 103, 105, 117, 130, 143, 156, 169, 181, 183, 184, 187, 189, 194, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 208, 209, 211, 213, 214, 215, 218, 219, 220, 221, 223, 224, 225, 226, 228, 229, 230, 234, 236, 239, 241, 243]

theorem transferred : RawEntry witness split 93639 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93639 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93639+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93639 frame ∧
      Highway (fun i => orbit v (93639+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x261
