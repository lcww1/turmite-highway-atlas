import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x898 244 0x1000000100000000000100000100200000100200000000100000000000100000000100200000000000000000000100200000100200000100000000100200000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 11969
#last_grid gridRef17x898 runRef17x898

namespace Ref17x898
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 214, 215, 216, 217, 218, 219, 222, 223, 225, 226, 227, 229, 230, 233, 236, 238, 239, 240, 242]
def split : Second.Split 15 := ⟨4,0,2,8,13,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,12),.north⟩
def schedule := 0x1000000100000000000100000100200000100200000000100000000000100000000100200000000000000000000100200000100200000100000000100200000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 214, 215, 216, 217, 218, 219, 222, 223, 225, 226, 227, 229, 230, 233, 236, 238, 239, 240, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 214, 215, 216, 217, 218, 219, 222, 223, 225, 226, 227, 229, 230, 233, 236, 238, 239, 240, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 11969 (start 21) gridRef17x898 := runRef17x898

theorem grid : Lift.gate 244 20 21 frame split 87433
    (Carrier.stop 244 schedule gridRef17x898) = true := by decide +kernel

theorem entered : Lift.Entry rule 87433 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,44,35⟩ 243 21 87433
    (Carrier.stop 244 schedule gridRef17x898) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87433 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87433 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 205, 206, 208, 211, 214, 215, 216, 217, 218, 219, 222, 223, 225, 226, 227, 229, 230, 233, 236, 238, 239, 240, 242]

theorem transferred : RawEntry witness split 87433 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87433 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87433 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=87433) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87433+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=87433) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87433 frame ∧
      Highway (fun i => orbit v (87433+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x898
