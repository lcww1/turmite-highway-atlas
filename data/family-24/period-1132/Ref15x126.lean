import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x126 220 0xe00000000100000100000000100200300000100000000100200300000000100000000100000000000100000000000000000100200000000000000100200300400000000000100000000100200000100000100200300000000100000100200300400500600000100000100000100200000000100000000100200000000000000000000100000100200300000000100200000100200000100000100200000000000100200300000000000100200300000100200000100200000100200300000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 11793
#last_grid gridRef15x126 runRef15x126

namespace Ref15x126
def rule := Lift.literal 219 [13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 93, 97, 100, 103, 107, 108, 109, 113, 114, 115, 118, 120, 123, 126, 127, 131, 133, 134, 135, 136, 137, 138, 141, 142, 144, 145, 148, 150, 152, 159, 161, 162, 166, 168, 171, 172, 174, 175, 176, 181, 182, 183, 184, 187, 188, 189, 190, 191, 193, 194, 195, 197, 198, 200, 201, 205, 206, 208, 212, 213, 215, 217, 218]
def split : Second.Split 13 := ⟨0,9,0,10,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,1),.west⟩
def schedule := 0xe00000000100000100000000100200300000100000000100200300000000100000000100000000000100000000000000000100200000000000000100200300400000000000100000000100200000100000100200300000000100000100200300400500600000100000100000100200000000100000000100200000000000000000000100000100200300000000100200000100200000100000100200000000000100200300000000000100200300000100200000100200000100200300000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 93, 97, 100, 103, 107, 108, 109, 113, 114, 115, 118, 120, 123, 126, 127, 131, 133, 134, 135, 136, 137, 138, 141, 142, 144, 145, 148, 150, 152, 159, 161, 162, 166, 168, 171, 172, 174, 175, 176, 181, 182, 183, 184, 187, 188, 189, 190, 191, 193, 194, 195, 197, 198, 200, 201, 205, 206, 208, 212, 213, 215, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=219) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 93, 97, 100, 103, 107, 108, 109, 113, 114, 115, 118, 120, 123, 126, 127, 131, 133, 134, 135, 136, 137, 138, 141, 142, 144, 145, 148, 150, 152, 159, 161, 162, 166, 168, 171, 172, 174, 175, 176, 181, 182, 183, 184, 187, 188, 189, 190, 191, 193, 194, 195, 197, 198, 200, 201, 205, 206, 208, 212, 213, 215, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 11793 (start 30) gridRef15x126 := runRef15x126

theorem grid : Lift.gate 220 39 30 frame split 93246
    (Carrier.stop 220 schedule gridRef15x126) = true := by decide +kernel

theorem entered : Lift.Entry rule 93246 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-20,43,49⟩ 219 30 93246
    (Carrier.stop 220 schedule gridRef15x126) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93246 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93246 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 88, 89, 90, 91, 92, 93, 97, 100, 103, 107, 108, 109, 113, 114, 115, 118, 120, 123, 126, 127, 131, 133, 134, 135, 136, 137, 138, 141, 142, 144, 145, 148, 150, 152, 159, 161, 162, 166, 168, 171, 172, 174, 175, 176, 181, 182, 183, 184, 187, 188, 189, 190, 191, 193, 194, 195, 197, 198, 200, 201, 205, 206, 208, 212, 213, 215, 217, 218]

theorem transferred : RawEntry witness split 93246 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93246 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93246 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93246) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93246+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=93246) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93246 frame ∧
      Highway (fun i => orbit v (93246+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x126
