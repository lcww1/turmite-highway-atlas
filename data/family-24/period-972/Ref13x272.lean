import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x272 229 0xc00000100200300000100200000000100000000000000100200000100200000100000100200300000100000100000000000000100000100200300000100000000100000000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 35 "" 16384 14400
#last_grid gridRef13x272 runRef13x272

namespace Ref13x272
def rule := Lift.literal 228 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 200, 202, 206, 208, 211, 214, 215, 216, 217, 219, 220, 223, 227]
def split : Second.Split 11 := ⟨6,7,3,2,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000100200300000100200000000100000000000000100200000100200000100000100200300000100000100000000000000100000100200300000100000000100000000000000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 200, 202, 206, 208, 211, 214, 215, 216, 217, 219, 220, 223, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=228) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 200, 202, 206, 208, 211, 214, 215, 216, 217, 219, 220, 223, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 14400 (start 35) gridRef13x272 := runRef13x272

theorem grid : Lift.gate 229 17 35 frame split 111634
    (Carrier.stop 229 schedule gridRef13x272) = true := by decide +kernel

theorem entered : Lift.Entry rule 111634 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-28,50,51⟩ 228 35 111634
    (Carrier.stop 229 schedule gridRef13x272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111634 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111634 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 182, 183, 184, 186, 187, 189, 193, 195, 196, 197, 198, 200, 202, 206, 208, 211, 214, 215, 216, 217, 219, 220, 223, 227]

theorem transferred : RawEntry witness split 111634 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111634 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111634 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111634) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111634+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=111634) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111634 frame ∧
      Highway (fun i => orbit v (111634+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x272
