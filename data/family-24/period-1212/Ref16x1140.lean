import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1140 210 0xf01000000100200000100200300400500000000100200000000000100000100000000100000000000000100000100000100200000000100200300400000100000000000000000000000000000100200000100200000000000100000000100000100200000100200300400000100000100000000100200000000000100000100200300000100000000000000100200000000000100000100000000100200300400500000100000100200300400000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 4513
#last_grid gridRef16x1140 runRef16x1140

namespace Ref16x1140
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 94, 99, 101, 107, 108, 110, 112, 113, 114, 117, 118, 119, 120, 122, 126, 128, 129, 130, 133, 134, 136, 138, 143, 146, 148, 149, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 174, 175, 178, 180, 182, 183, 184, 185, 187, 188, 190, 192, 193, 194, 197, 198, 204, 207]
def split : Second.Split 14 := ⟨6,1,14,5,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-10),.east⟩
def schedule := 0xf01000000100200000100200300400500000000100200000000000100000100000000100000000000000100000100000100200000000100200300400000100000000000000000000000000000100200000100200000000000100000000100000100200000100200300400000100000100000000100200000000000100000100200300000100000000000000100200000000000100000100000000100200300400500000100000100200300400000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 94, 99, 101, 107, 108, 110, 112, 113, 114, 117, 118, 119, 120, 122, 126, 128, 129, 130, 133, 134, 136, 138, 143, 146, 148, 149, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 174, 175, 178, 180, 182, 183, 184, 185, 187, 188, 190, 192, 193, 194, 197, 198, 204, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 94, 99, 101, 107, 108, 110, 112, 113, 114, 117, 118, 119, 120, 122, 126, 128, 129, 130, 133, 134, 136, 138, 143, 146, 148, 149, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 174, 175, 178, 180, 182, 183, 184, 185, 187, 188, 190, 192, 193, 194, 197, 198, 204, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 4513 (start 23) gridRef16x1140 := runRef16x1140

theorem grid : Lift.gate 210 18 23 frame split 49444
    (Carrier.stop 210 schedule gridRef16x1140) = true := by decide +kernel

theorem entered : Lift.Entry rule 49444 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,37,35⟩ 209 23 49444
    (Carrier.stop 210 schedule gridRef16x1140) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49444 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49444 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [14, 30, 46, 62, 78, 94, 99, 101, 107, 108, 110, 112, 113, 114, 117, 118, 119, 120, 122, 126, 128, 129, 130, 133, 134, 136, 138, 143, 146, 148, 149, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 167, 169, 174, 175, 178, 180, 182, 183, 184, 185, 187, 188, 190, 192, 193, 194, 197, 198, 204, 207]

theorem transferred : RawEntry witness split 49444 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49444 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49444 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49444) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49444+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49444) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49444 frame ∧
      Highway (fun i => orbit v (49444+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1140
