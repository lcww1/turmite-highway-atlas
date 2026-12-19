import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x040 251 0xc00000100200300000000100200000000000100200300400500000000000000000000100200300400000100000000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 13278
#last_grid gridRef13x040 runRef13x040

namespace Ref13x040
def rule := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 223, 228, 229, 230, 231, 232, 233, 239, 240, 241, 244, 245, 249]
def split : Second.Split 11 := ⟨0,3,4,8,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0xc00000100200300000000100200000000000100200300400500000000000000000000100200300400000100000000100200300000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 223, 228, 229, 230, 231, 232, 233, 239, 240, 241, 244, 245, 249]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=250) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 223, 228, 229, 230, 231, 232, 233, 239, 240, 241, 244, 245, 249]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 13278 (start 19) gridRef13x040 := runRef13x040

theorem grid : Lift.gate 251 18 19 frame split 104208
    (Carrier.stop 251 schedule gridRef13x040) = true := by decide +kernel

theorem entered : Lift.Entry rule 104208 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,44,47⟩ 250 19 104208
    (Carrier.stop 251 schedule gridRef13x040) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104208 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104208 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 249 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 220, 221, 223, 228, 229, 230, 231, 232, 233, 239, 240, 241, 244, 245, 249]

theorem transferred : RawEntry witness split 104208 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104208 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104208 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104208) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104208+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=104208) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104208 frame ∧
      Highway (fun i => orbit v (104208+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x040
