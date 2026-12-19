import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x419 248 0xf00000100200300000000000000100200000100000000100200300000100200000000000000100200000100200000100000100200000000000100200300000000000000100200300400000100200300000000000100200300000000000000100000100200300400000000000000000000100000000000000100000000100000100000100000000100200300000000000000000100200300000100200300400500000100000100200000000000000000100000000000100200000100000100200300000000100200000000000100200300000100000100200300000100000100200300000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 12838
#last_grid gridRef16x419 runRef16x419

namespace Ref16x419
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 223, 224, 225, 226, 229, 233, 234, 236, 239, 240, 241, 242, 246]
def split : Second.Split 14 := ⟨9,11,0,2,1,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-10),.south⟩
def schedule := 0xf00000100200300000000000000100200000100000000100200300000100200000000000000100200000100200000100000100200000000000100200300000000000000100200300400000100200300000000000100200300000000000000100000100200300400000000000000000000100000000000000100000000100000100000100000000100200300000000000000000100200300000100200300400500000100000100200000000000000000100000000000100200000100000100200300000000100200000000000100200300000100000100200300000100000100200300000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 223, 224, 225, 226, 229, 233, 234, 236, 239, 240, 241, 242, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 223, 224, 225, 226, 229, 233, 234, 236, 239, 240, 241, 242, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 12838 (start 24) gridRef16x419 := runRef16x419

theorem grid : Lift.gate 248 20 24 frame split 86957
    (Carrier.stop 248 schedule gridRef16x419) = true := by decide +kernel

theorem entered : Lift.Entry rule 86957 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,43,36⟩ 247 24 86957
    (Carrier.stop 248 schedule gridRef16x419) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86957 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86957 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 223, 224, 225, 226, 229, 233, 234, 236, 239, 240, 241, 242, 246]

theorem transferred : RawEntry witness split 86957 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86957 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86957 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=86957) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86957+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=86957) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86957 frame ∧
      Highway (fun i => orbit v (86957+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x419
