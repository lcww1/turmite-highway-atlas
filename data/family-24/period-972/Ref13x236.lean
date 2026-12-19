import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x236 245 0xc00d00e00000000100200000000000000000100200300000100200000000100200300000100200000000100200300000100200300000100200000000000000000100000000000100200000100200300000100000100200300000000000100000100200300400500600000000000100200000000100200300000100200300000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 14619
#last_grid gridRef13x236 runRef13x236

namespace Ref13x236
def rule := Lift.literal 244 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 191, 195, 198, 199, 200, 202, 203, 204, 205, 206, 209, 213, 217, 218, 221, 225, 226, 229, 233, 234, 235, 236, 237, 240, 241]
def split : Second.Split 11 := ⟨1,9,8,7,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-24),.east⟩
def schedule := 0xc00d00e00000000100200000000000000000100200300000100200000000100200300000100200000000100200300000100200300000100200000000000000000100000000000100200000100200300000100000100200300000000000100000100200300400500600000000000100200000000100200300000100200300000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 191, 195, 198, 199, 200, 202, 203, 204, 205, 206, 209, 213, 217, 218, 221, 225, 226, 229, 233, 234, 235, 236, 237, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=244) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 191, 195, 198, 199, 200, 202, 203, 204, 205, 206, 209, 213, 217, 218, 221, 225, 226, 229, 233, 234, 235, 236, 237, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 14619 (start 23) gridRef13x236 := runRef13x236

theorem grid : Lift.gate 245 20 23 frame split 109504
    (Carrier.stop 245 schedule gridRef13x236) = true := by decide +kernel

theorem entered : Lift.Entry rule 109504 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-32,43,55⟩ 244 23 109504
    (Carrier.stop 245 schedule gridRef13x236) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109504 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109504 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 160, 164, 168, 169, 172, 173, 174, 181, 183, 184, 185, 189, 191, 195, 198, 199, 200, 202, 203, 204, 205, 206, 209, 213, 217, 218, 221, 225, 226, 229, 233, 234, 235, 236, 237, 240, 241]

theorem transferred : RawEntry witness split 109504 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109504 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109504 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109504) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109504+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=109504) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109504 frame ∧
      Highway (fun i => orbit v (109504+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x236
