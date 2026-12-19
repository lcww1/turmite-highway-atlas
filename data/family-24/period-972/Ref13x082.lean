import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x082 189 0xc00d00000000100200300400500000100200300000100000000000000100200000000100000000000000100200000100200000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2644
#last_grid gridRef13x082 runRef13x082

namespace Ref13x082
def rule := Lift.literal 188 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 152, 154, 155, 158, 161, 162, 163, 164, 166, 167, 170, 171, 172, 173, 175, 179, 185, 186]
def split : Second.Split 11 := ⟨0,6,10,8,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0xc00d00000000100200300400500000100200300000100000000000000100200000000100000000000000100200000100200000000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 152, 154, 155, 158, 161, 162, 163, 164, 166, 167, 170, 171, 172, 173, 175, 179, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=188) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 152, 154, 155, 158, 161, 162, 163, 164, 166, 167, 170, 171, 172, 173, 175, 179, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 2644 (start 12) gridRef13x082 := runRef13x082

theorem grid : Lift.gate 189 18 12 frame split 29990
    (Carrier.stop 189 schedule gridRef13x082) = true := by decide +kernel

theorem entered : Lift.Entry rule 29990 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,33,36⟩ 188 12 29990
    (Carrier.stop 189 schedule gridRef13x082) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29990 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29990 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 151, 152, 154, 155, 158, 161, 162, 163, 164, 166, 167, 170, 171, 172, 173, 175, 179, 185, 186]

theorem transferred : RawEntry witness split 29990 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29990 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29990 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29990) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29990+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29990) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29990 frame ∧
      Highway (fun i => orbit v (29990+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x082
