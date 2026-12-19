import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x428 229 0xc00d00000100000100200300400500000100200000100200000100200300000100000000100000100200000000100200300400500000100200000100000000100200300000000000000000100000100000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 10889
#last_grid gridRef13x428 runRef13x428

namespace Ref13x428
def rule := Lift.literal 228 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 199, 200, 203, 205, 206, 208, 212, 215, 218, 224, 226]
def split : Second.Split 11 := ⟨3,5,8,5,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00000100000100200300400500000100200000100200000100200300000100000000100000100200000000100200300400500000100200000100000000100200300000000000000000100000100000100200300400000100200000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 199, 200, 203, 205, 206, 208, 212, 215, 218, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 199, 200, 203, 205, 206, 208, 212, 215, 218, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 10889 (start 29) gridRef13x428 := runRef13x428

theorem grid : Lift.gate 229 20 29 frame split 99600
    (Carrier.stop 229 schedule gridRef13x428) = true := by decide +kernel

theorem entered : Lift.Entry rule 99600 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-24,49,51⟩ 228 29 99600
    (Carrier.stop 229 schedule gridRef13x428) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99600 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99600 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 170, 175, 177, 179, 180, 181, 182, 183, 187, 188, 190, 193, 199, 200, 203, 205, 206, 208, 212, 215, 218, 224, 226]

theorem transferred : RawEntry witness split 99600 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99600 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99600 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=99600) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99600+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=99600) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99600 frame ∧
      Highway (fun i => orbit v (99600+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x428
