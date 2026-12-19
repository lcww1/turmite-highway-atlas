import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x088 246 0xf00000000000000100000100000000000100200300000100200000000000000100000100000100200300000100200000000000100000100000000100200000000100000100000100200300000000100000000000100200000100000100200300400000000100200000100200000100000000100200000000100000100200000000000100200300400000000000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 3062
#last_grid gridRef16x088 runRef16x088

namespace Ref16x088
def rule := Lift.literal 245 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 153, 154, 159, 160, 161, 164, 166, 167, 170, 171, 173, 176, 179, 180, 185, 187, 190, 191, 192, 194, 195, 199, 201, 203, 204, 207, 208, 210, 212, 213, 214, 217, 221, 223, 225, 226, 227, 228, 231, 235, 236, 237, 239, 241, 242, 243, 244]
def split : Second.Split 14 := ⟨11,7,1,0,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000000000000100000100000000000100200300000100200000000000000100000100000100200300000100200000000000100000100000000100200000000100000100000100200300000000100000000000100200000100000100200300400000000100200000100200000100000000100200000000100000100200000000000100200300400000000000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 153, 154, 159, 160, 161, 164, 166, 167, 170, 171, 173, 176, 179, 180, 185, 187, 190, 191, 192, 194, 195, 199, 201, 203, 204, 207, 208, 210, 212, 213, 214, 217, 221, 223, 225, 226, 227, 228, 231, 235, 236, 237, 239, 241, 242, 243, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=245) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 153, 154, 159, 160, 161, 164, 166, 167, 170, 171, 173, 176, 179, 180, 185, 187, 190, 191, 192, 194, 195, 199, 201, 203, 204, 207, 208, 210, 212, 213, 214, 217, 221, 223, 225, 226, 227, 228, 231, 235, 236, 237, 239, 241, 242, 243, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 3062 (start 12) gridRef16x088 := runRef16x088

theorem grid : Lift.gate 246 18 12 frame split 34602
    (Carrier.stop 246 schedule gridRef16x088) = true := by decide +kernel

theorem entered : Lift.Entry rule 34602 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,31,29⟩ 245 12 34602
    (Carrier.stop 246 schedule gridRef16x088) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34602 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34602 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 153, 154, 159, 160, 161, 164, 166, 167, 170, 171, 173, 176, 179, 180, 185, 187, 190, 191, 192, 194, 195, 199, 201, 203, 204, 207, 208, 210, 212, 213, 214, 217, 221, 223, 225, 226, 227, 228, 231, 235, 236, 237, 239, 241, 242, 243, 244]

theorem transferred : RawEntry witness split 34602 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34602 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34602 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34602) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34602+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=34602) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34602 frame ∧
      Highway (fun i => orbit v (34602+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x088
