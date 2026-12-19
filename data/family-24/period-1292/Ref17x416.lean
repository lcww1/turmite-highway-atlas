import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x416 241 0x1000000100000100200000100000100000100200300400000100200000100000000000100000100200300400500600700000100000000000000000000000000000100200000000000000100200300000100000100000100000000000000100000100000100000000000000100200000100000100000000000000100200000000000000100200000000000000000000000100000100200300400000100200000100000100000100200000000000100200000100200000000100000100200300400000000000100200000000100200000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 14928
#last_grid gridRef17x416 runRef17x416

namespace Ref17x416
def rule := Lift.literal 240 [15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 222, 225, 230, 232, 234, 237, 239]
def split : Second.Split 15 := ⟨1,12,0,11,1,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-4),.south⟩
def schedule := 0x1000000100000100200000100000100000100200300400000100200000100000000000100000100200300400500600700000100000000000000000000000000000100200000000000000100200300000100000100000100000000000000100000100000100000000000000100200000100000100000000000000100200000000000000100200000000000000000000000100000100200300400000100200000100000100000100200000000000100200000100200000000100000100200300400000000000100200000000100200000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 222, 225, 230, 232, 234, 237, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=240) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 222, 225, 230, 232, 234, 237, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 14928 (start 26) gridRef17x416 := runRef17x416

theorem grid : Lift.gate 241 23 26 frame split 101773
    (Carrier.stop 241 schedule gridRef17x416) = true := by decide +kernel

theorem entered : Lift.Entry rule 101773 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,45,46⟩ 240 26 101773
    (Carrier.stop 241 schedule gridRef17x416) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101773 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101773 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [15, 32, 49, 66, 83, 100, 102, 103, 106, 107, 110, 111, 112, 117, 119, 120, 123, 126, 127, 128, 131, 133, 135, 138, 143, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 160, 161, 162, 163, 165, 167, 170, 171, 172, 173, 175, 177, 179, 180, 181, 182, 184, 186, 188, 192, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 205, 206, 208, 216, 218, 219, 220, 222, 225, 230, 232, 234, 237, 239]

theorem transferred : RawEntry witness split 101773 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101773 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101773 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101773) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101773+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=101773) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101773 frame ∧
      Highway (fun i => orbit v (101773+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x416
