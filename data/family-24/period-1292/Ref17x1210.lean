import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1210 242 0x1000000000100000000000000000100200300400000000000100000100200000100000000100000100200300000000100200000100000000000000100000100000100200300400500000000100200300400000100000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 35 "" 16384 21837
#last_grid gridRef17x1210 runRef17x1210

namespace Ref17x1210
def rule := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 192, 193, 199, 201, 203, 204, 205, 206, 208, 211, 212, 216, 218, 219, 221, 224, 226, 227, 228, 233, 234, 235, 236, 237, 239, 240]
def split : Second.Split 15 := ⟨5,5,10,7,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000100000000000000000100200300400000000000100000100200000100000000100000100200300000000100200000100000000000000100000100000100200300400500000000100200300400000100000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 192, 193, 199, 201, 203, 204, 205, 206, 208, 211, 212, 216, 218, 219, 221, 224, 226, 227, 228, 233, 234, 235, 236, 237, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=241) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 192, 193, 199, 201, 203, 204, 205, 206, 208, 211, 212, 216, 218, 219, 221, 224, 226, 227, 228, 233, 234, 235, 236, 237, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 21837 (start 35) gridRef17x1210 := runRef17x1210

theorem grid : Lift.gate 242 13 35 frame split 160239
    (Carrier.stop 242 schedule gridRef17x1210) = true := by decide +kernel

theorem entered : Lift.Entry rule 160239 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-20,55,52⟩ 241 35 160239
    (Carrier.stop 242 schedule gridRef17x1210) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 160239 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 160239 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 187, 192, 193, 199, 201, 203, 204, 205, 206, 208, 211, 212, 216, 218, 219, 221, 224, 226, 227, 228, 233, 234, 235, 236, 237, 239, 240]

theorem transferred : RawEntry witness split 160239 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 160239 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 160239 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=160239) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (160239+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=160239) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 160239 frame ∧
      Highway (fun i => orbit v (160239+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1210
