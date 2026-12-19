import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x197 253 0x1000000000100200300400000000000100000100000100000000100200300400000100200300400500600000000000100200000000000000100000000100200300400000100200000100200000000000100000000100200300000100200000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 16585
#last_grid gridRef17x197 runRef17x197

namespace Ref17x197
def rule := Lift.literal 252 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 193, 197, 198, 200, 201, 202, 205, 208, 213, 214, 216, 217, 218, 219, 222, 223, 224, 231, 236, 237, 239, 241, 243, 244, 245, 250, 251]
def split : Second.Split 15 := ⟨12,1,10,0,12,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000100200300400000000000100000100000100000000100200300400000100200300400500600000000000100200000000000000100000000100200300400000100200000100200000000000100000000100200300000100200000000100200300400000000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 253 schedule :=
  Lift.checked (k:=252) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 193, 197, 198, 200, 201, 202, 205, 208, 213, 214, 216, 217, 218, 219, 222, 223, 224, 231, 236, 237, 239, 241, 243, 244, 245, 250, 251]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=252) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 193, 197, 198, 200, 201, 202, 205, 208, 213, 214, 216, 217, 218, 219, 222, 223, 224, 231, 236, 237, 239, 241, 243, 244, 245, 250, 251]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 253 schedule 16585 (start 22) gridRef17x197 := runRef17x197

theorem grid : Lift.gate 253 14 22 frame split 119999
    (Carrier.stop 253 schedule gridRef17x197) = true := by decide +kernel

theorem entered : Lift.Entry rule 119999 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,42,51⟩ 252 22 119999
    (Carrier.stop 253 schedule gridRef17x197) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119999 ≤ 252 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119999 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 251 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 184, 189, 190, 193, 197, 198, 200, 201, 202, 205, 208, 213, 214, 216, 217, 218, 219, 222, 223, 224, 231, 236, 237, 239, 241, 243, 244, 245, 250, 251]

theorem transferred : RawEntry witness split 119999 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119999 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119999 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=119999) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119999+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=119999) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 252 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119999 frame ∧
      Highway (fun i => orbit v (119999+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=252) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x197
