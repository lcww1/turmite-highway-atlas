import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x072 247 0xf00000000000000100000000100000000000000100200000000000000000100000000000100000000100200000100200300000100000100000100200000100000100200300400500600000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 15373
#last_grid gridRef16x072 runRef16x072

namespace Ref16x072
def rule := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 230, 231, 234, 235, 236, 237, 239, 240, 242, 243, 244, 245]
def split : Second.Split 14 := ⟨11,8,2,0,4,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf00000000000000100000000100000000000000100200000000000000000100000000000100000000100200000100200300000100000100000100200000100000100200300400500600000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 230, 231, 234, 235, 236, 237, 239, 240, 242, 243, 244, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 230, 231, 234, 235, 236, 237, 239, 240, 242, 243, 244, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 15373 (start 17) gridRef16x072 := runRef16x072

theorem grid : Lift.gate 247 21 17 frame split 112935
    (Carrier.stop 247 schedule gridRef16x072) = true := by decide +kernel

theorem entered : Lift.Entry rule 112935 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,49,47⟩ 246 17 112935
    (Carrier.stop 247 schedule gridRef16x072) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112935 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112935 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 230, 231, 234, 235, 236, 237, 239, 240, 242, 243, 244, 245]

theorem transferred : RawEntry witness split 112935 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112935 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112935 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112935) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112935+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112935) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112935 frame ∧
      Highway (fun i => orbit v (112935+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x072
