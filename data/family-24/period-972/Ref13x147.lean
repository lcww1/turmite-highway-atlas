import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x147 250 0xc00d00e00f00000000100200000000100200000000100000100000100000000000000000100000100200300000100000000100000100200000000100200000100200300400500600000000000100000100000000000100000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 31 "" 16384 13554
#last_grid gridRef13x147 runRef13x147

namespace Ref13x147
def rule := Lift.literal 249 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 193, 194, 195, 197, 199, 200, 201, 208, 211, 212, 215, 217, 218, 220, 224, 226, 227, 228, 229, 230, 232, 234, 236, 237, 240, 241, 244, 245]
def split : Second.Split 11 := ⟨1,2,3,7,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00e00f00000000100200000000100200000000100000100000100000000000000000100000100200300000100000000100000100200000000100200000100200300400500600000000000100000100000000000100000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 250 schedule :=
  Lift.checked (k:=249) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 193, 194, 195, 197, 199, 200, 201, 208, 211, 212, 215, 217, 218, 220, 224, 226, 227, 228, 229, 230, 232, 234, 236, 237, 240, 241, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=249) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 193, 194, 195, 197, 199, 200, 201, 208, 211, 212, 215, 217, 218, 220, 224, 226, 227, 228, 229, 230, 232, 234, 236, 237, 240, 241, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 250 schedule 13554 (start 31) gridRef13x147 := runRef13x147

theorem grid : Lift.gate 250 18 31 frame split 103686
    (Carrier.stop 250 schedule gridRef13x147) = true := by decide +kernel

theorem entered : Lift.Entry rule 103686 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-29,46,52⟩ 249 31 103686
    (Carrier.stop 250 schedule gridRef13x147) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103686 ≤ 249 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103686 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 193, 194, 195, 197, 199, 200, 201, 208, 211, 212, 215, 217, 218, 220, 224, 226, 227, 228, 229, 230, 232, 234, 236, 237, 240, 241, 244, 245]

theorem transferred : RawEntry witness split 103686 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103686 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103686 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=103686) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103686+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=103686) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 249 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103686 frame ∧
      Highway (fun i => orbit v (103686+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=249) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x147
