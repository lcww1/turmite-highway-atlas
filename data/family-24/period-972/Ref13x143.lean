import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x143 229 0xc00d00e00f01000000100200300400500600700800900a00b00000000000000100000100200300400000100000100200000100000100200000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100000100200300400000100000100200000100000100200000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 8518
#last_grid gridRef13x143 runRef13x143

namespace Ref13x143
def rule := Lift.literal 228 [11, 24, 37, 50, 63, 76, 77, 81, 82, 85, 88, 90, 93, 95, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182, 183, 187, 188, 191, 194, 196, 199, 201, 206, 208, 209, 210, 211, 223]
def split : Second.Split 11 := ⟨1,1,11,7,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00000000000000100000100200300400000100000100200000100000100200000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100000100200300400000100000100200000100000100200000100200000000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[11, 24, 37, 50, 63, 76, 77, 81, 82, 85, 88, 90, 93, 95, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182, 183, 187, 188, 191, 194, 196, 199, 201, 206, 208, 209, 210, 211, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=228) (rs:=[11, 24, 37, 50, 63, 76, 77, 81, 82, 85, 88, 90, 93, 95, 100, 102, 103, 104, 105, 117, 130, 143, 156, 169, 182, 183, 187, 188, 191, 194, 196, 199, 201, 206, 208, 209, 210, 211, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 8518 (start 25) gridRef13x143 := runRef13x143

theorem grid : Lift.gate 229 14 25 frame split 78578
    (Carrier.stop 229 schedule gridRef13x143) = true := by decide +kernel

theorem entered : Lift.Entry rule 78578 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,40,43⟩ 228 25 78578
    (Carrier.stop 229 schedule gridRef13x143) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78578 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78578 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 81, 82, 85, 88, 90, 93, 95, 100, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 78578 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78578 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78578 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78578) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78578+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78578) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78578 frame ∧
      Highway (fun i => orbit v (78578+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x143
