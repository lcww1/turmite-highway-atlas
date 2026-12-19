import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1209 224 0x1001101201300000000000000000100200300000000100200300000100200300000100200300000100000000100000100000100000100000000000000100000000000100000100200300400000100200300400500600000000000000100200000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 16026
#last_grid gridRef17x1209 runRef17x1209

namespace Ref17x1209
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 163, 164, 165, 166, 173, 178, 180, 181, 182, 184, 185, 186, 187, 189, 191, 193, 195, 196, 198, 202, 206, 210, 211, 215, 216, 217, 218, 219]
def split : Second.Split 15 := ⟨5,5,9,7,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101201300000000000000000100200300000000100200300000100200300000100200300000100000000100000100000100000100000000000000100000000000100000100200300400000100200300400500600000000000000100200000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 163, 164, 165, 166, 173, 178, 180, 181, 182, 184, 185, 186, 187, 189, 191, 193, 195, 196, 198, 202, 206, 210, 211, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 163, 164, 165, 166, 173, 178, 180, 181, 182, 184, 185, 186, 187, 189, 191, 193, 195, 196, 198, 202, 206, 210, 211, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 16026 (start 25) gridRef17x1209 := runRef17x1209

theorem grid : Lift.gate 224 13 25 frame split 112329
    (Carrier.stop 224 schedule gridRef17x1209) = true := by decide +kernel

theorem entered : Lift.Entry rule 112329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,47,45⟩ 223 25 112329
    (Carrier.stop 224 schedule gridRef17x1209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112329 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 163, 164, 165, 166, 173, 178, 180, 181, 182, 184, 185, 186, 187, 189, 191, 193, 195, 196, 198, 202, 206, 210, 211, 215, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 112329 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112329 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=112329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112329+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=112329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112329 frame ∧
      Highway (fun i => orbit v (112329+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1209
