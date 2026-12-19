import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x046 245 0x1000000100000100000000000100200000000100200300000100200300400000100000000100000000000000100000100200000000000100200000000100200300400000100000100000100200000100200300400000100000000100000100200300400500000000000000000000100000000000100200000100000100000100200300000000100200300000100000000100200000000100200300400500000100000000000100200000100000000000100200000100200000100200000100000000100200000100000100000100000100200000000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 18597
#last_grid gridRef17x046 runRef17x046

namespace Ref17x046
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 99, 101, 102, 103, 104, 107, 109, 111, 113, 116, 117, 119, 122, 125, 128, 129, 130, 132, 135, 136, 137, 139, 145, 146, 149, 150, 152, 156, 157, 161, 163, 165, 168, 169, 170, 172, 173, 174, 175, 176, 177, 183, 185, 186, 188, 193, 196, 198, 200, 205, 206, 209, 210, 211, 214, 216, 217, 218, 219, 221, 222, 224, 229, 233, 234, 237, 238, 239, 241, 243]
def split : Second.Split 15 := ⟨0,2,14,12,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,19),.west⟩
def schedule := 0x1000000100000100000000000100200000000100200300000100200300400000100000000100000000000000100000100200000000000100200000000100200300400000100000100000100200000100200300400000100000000100000100200300400500000000000000000000100000000000100200000100000100000100200300000000100200300000100000000100200000000100200300400500000100000000000100200000100000000000100200000100200000100200000100000000100200000100000100000100000100200000000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 104, 107, 109, 111, 113, 116, 117, 119, 122, 125, 128, 129, 130, 132, 135, 136, 137, 139, 145, 146, 149, 150, 152, 156, 157, 161, 163, 165, 168, 169, 170, 172, 173, 174, 175, 176, 177, 183, 185, 186, 188, 193, 196, 198, 200, 205, 206, 209, 210, 211, 214, 216, 217, 218, 219, 221, 222, 224, 229, 233, 234, 237, 238, 239, 241, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 104, 107, 109, 111, 113, 116, 117, 119, 122, 125, 128, 129, 130, 132, 135, 136, 137, 139, 145, 146, 149, 150, 152, 156, 157, 161, 163, 165, 168, 169, 170, 172, 173, 174, 175, 176, 177, 183, 185, 186, 188, 193, 196, 198, 200, 205, 206, 209, 210, 211, 214, 216, 217, 218, 219, 221, 222, 224, 229, 233, 234, 237, 238, 239, 241, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 18597 (start 27) gridRef17x046 := runRef17x046

theorem grid : Lift.gate 245 15 27 frame split 123326
    (Carrier.stop 245 schedule gridRef17x046) = true := by decide +kernel

theorem entered : Lift.Entry rule 123326 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-31,43,54⟩ 244 27 123326
    (Carrier.stop 245 schedule gridRef17x046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 123326 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 123326 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [15, 32, 49, 66, 83, 99, 101, 102, 103, 104, 107, 109, 111, 113, 116, 117, 119, 122, 125, 128, 129, 130, 132, 135, 136, 137, 139, 145, 146, 149, 150, 152, 156, 157, 161, 163, 165, 168, 169, 170, 172, 173, 174, 175, 176, 177, 183, 185, 186, 188, 193, 196, 198, 200, 205, 206, 209, 210, 211, 214, 216, 217, 218, 219, 221, 222, 224, 229, 233, 234, 237, 238, 239, 241, 243]

theorem transferred : RawEntry witness split 123326 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 123326 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 123326 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=123326) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (123326+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=123326) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 123326 frame ∧
      Highway (fun i => orbit v (123326+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x046
