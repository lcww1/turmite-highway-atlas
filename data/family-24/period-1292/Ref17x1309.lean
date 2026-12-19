import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1309 247 0x1001100000000100200000000000000000000000000000000000100200000100200000100000000000100000000000000000000000000100200000100000000100200000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 8434
#last_grid gridRef17x1309 runRef17x1309

namespace Ref17x1309
def rule := Lift.literal 246 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 224, 227, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 243, 244]
def split : Second.Split 15 := ⟨5,11,13,7,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,11),.north⟩
def schedule := 0x1001100000000100200000000000000000000000000000000000100200000100200000100000000000100000000000000000000000000100200000100000000100200000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 224, 227, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 243, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=246) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 224, 227, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 243, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 8434 (start 19) gridRef17x1309 := runRef17x1309

theorem grid : Lift.gate 247 20 19 frame split 68311
    (Carrier.stop 247 schedule gridRef17x1309) = true := by decide +kernel

theorem entered : Lift.Entry rule 68311 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-10,41,30⟩ 246 19 68311
    (Carrier.stop 247 schedule gridRef17x1309) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68311 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68311 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 224, 227, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 243, 244]

theorem transferred : RawEntry witness split 68311 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68311 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68311 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68311) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68311+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68311) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68311 frame ∧
      Highway (fun i => orbit v (68311+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1309
