import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x031 255 0xc00000000100000000100200300000000000100000000100200000000000000000100000100000000100200300000000000000100000000100000000000100200000000100000000100000000100000100200300000000100200000100000100000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000100000000000100200300400000000100200000100000100000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 32 "" 16384 9897
#last_grid gridRef13x031 runRef13x031

namespace Ref13x031
def rule := Lift.literal 254 [11, 24, 37, 50, 63, 80, 82, 84, 86, 88, 91, 92, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 186, 188, 190, 192, 194, 197, 198, 202, 204, 205, 207, 208, 210, 211, 214, 215, 216, 218, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 236, 237, 240, 241, 243, 244, 245, 249, 250, 252, 253]
def split : Second.Split 11 := ⟨8,7,4,0,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,22),.north⟩
def schedule := 0xc00000000100000000100200300000000000100000000100200000000000000000100000100000000100200300000000000000100000000100000000000100200000000100000000100000000100000100200300000000100200000100000100000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000100000000000100200300400000000100200000100000100000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 255 schedule :=
  Lift.checked (k:=254) (rs:=[11, 24, 37, 50, 63, 80, 82, 84, 86, 88, 91, 92, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 186, 188, 190, 192, 194, 197, 198, 202, 204, 205, 207, 208, 210, 211, 214, 215, 216, 218, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 236, 237, 240, 241, 243, 244, 245, 249, 250, 252, 253]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=254) (rs:=[11, 24, 37, 50, 63, 80, 82, 84, 86, 88, 91, 92, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 186, 188, 190, 192, 194, 197, 198, 202, 204, 205, 207, 208, 210, 211, 214, 215, 216, 218, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 236, 237, 240, 241, 243, 244, 245, 249, 250, 252, 253]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 255 schedule 9897 (start 32) gridRef13x031 := runRef13x031

theorem grid : Lift.gate 255 13 32 frame split 87849
    (Carrier.stop 255 schedule gridRef13x031) = true := by decide +kernel

theorem entered : Lift.Entry rule 87849 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-17,52,41⟩ 254 32 87849
    (Carrier.stop 255 schedule gridRef13x031) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87849 ≤ 254 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87849 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 253 [11, 24, 37, 50, 63, 80, 82, 84, 86, 88, 91, 92, 97, 98, 99, 101, 103, 104, 117, 130, 143, 156, 169, 186, 188, 190, 192, 194, 197, 198, 202, 204, 205, 207, 208, 210, 211, 214, 215, 216, 218, 219, 221, 222, 223, 224, 228, 229, 231, 233, 234, 235, 236, 237, 240, 241, 243, 244, 245, 249, 250, 252, 253]

theorem transferred : RawEntry witness split 87849 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87849 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87849 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87849) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87849+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=87849) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 254 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87849 frame ∧
      Highway (fun i => orbit v (87849+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=254) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x031
