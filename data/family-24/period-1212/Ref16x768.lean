import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x768 243 0xf00000100200000100200000100200000000000000000000100200000000000100000100000100200300400500000000100200300400500600000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 18912
#last_grid gridRef16x768 runRef16x768

namespace Ref16x768
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 211, 212, 218, 220, 222, 223, 224, 227, 228, 229, 230, 231, 232, 235, 238, 241]
def split : Second.Split 14 := ⟨8,0,11,3,12,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,19),.north⟩
def schedule := 0xf00000100200000100200000100200000000000000000000100200000000000100000100000100200300400500000000100200300400500600000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 211, 212, 218, 220, 222, 223, 224, 227, 228, 229, 230, 231, 232, 235, 238, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 211, 212, 218, 220, 222, 223, 224, 227, 228, 229, 230, 231, 232, 235, 238, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 18912 (start 26) gridRef16x768 := runRef16x768

theorem grid : Lift.gate 243 13 26 frame split 129251
    (Carrier.stop 243 schedule gridRef16x768) = true := by decide +kernel

theorem entered : Lift.Entry rule 129251 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-29,48,50⟩ 242 26 129251
    (Carrier.stop 243 schedule gridRef16x768) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 129251 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 129251 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 211, 212, 218, 220, 222, 223, 224, 227, 228, 229, 230, 231, 232, 235, 238, 241]

theorem transferred : RawEntry witness split 129251 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 129251 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 129251 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=129251) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (129251+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=129251) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 129251 frame ∧
      Highway (fun i => orbit v (129251+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x768
