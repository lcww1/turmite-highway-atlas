import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1034 224 0x1000000000100200000100000100000100000100000100000000100200300400500000000100000000100000100200300000000000100000100000000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 13517
#last_grid gridRef17x1034 runRef17x1034

namespace Ref17x1034
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 207, 208, 210, 212, 214, 216, 218, 221, 222]
def split : Second.Split 15 := ⟨4,8,10,8,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000100200000100000100000100000100000100000000100200300400500000000100000000100000100200300000000000100000100000000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 207, 208, 210, 212, 214, 216, 218, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 207, 208, 210, 212, 214, 216, 218, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 13517 (start 19) gridRef17x1034 := runRef17x1034

theorem grid : Lift.gate 224 13 19 frame split 103839
    (Carrier.stop 224 schedule gridRef17x1034) = true := by decide +kernel

theorem entered : Lift.Entry rule 103839 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,40,49⟩ 223 19 103839
    (Carrier.stop 224 schedule gridRef17x1034) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103839 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103839 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 185, 187, 189, 190, 191, 195, 197, 198, 200, 201, 207, 208, 210, 212, 214, 216, 218, 221, 222]

theorem transferred : RawEntry witness split 103839 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103839 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103839 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103839) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103839+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103839) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103839 frame ∧
      Highway (fun i => orbit v (103839+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1034
