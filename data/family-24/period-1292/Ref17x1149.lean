import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1149 218 0x1000000000000000100000100000000000100000100200000000000000100200300400000100000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 49 "" 16384 9758
#last_grid gridRef17x1149 runRef17x1149

namespace Ref17x1149
def rule := Lift.literal 217 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 194, 199, 200, 201, 202, 205, 207, 208, 209, 211, 213, 214, 215, 216]
def split : Second.Split 15 := ⟨5,1,13,7,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,30),.west⟩
def schedule := 0x1000000000000000100000100000000000100000100200000000000000100200300400000100000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 194, 199, 200, 201, 202, 205, 207, 208, 209, 211, 213, 214, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=217) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 194, 199, 200, 201, 202, 205, 207, 208, 209, 211, 213, 214, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 9758 (start 49) gridRef17x1149 := runRef17x1149

theorem grid : Lift.gate 218 16 49 frame split 98840
    (Carrier.stop 218 schedule gridRef17x1149) = true := by decide +kernel

theorem entered : Lift.Entry rule 98840 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-45,-11,55,46⟩ 217 49 98840
    (Carrier.stop 218 schedule gridRef17x1149) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98840 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98840 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 194, 199, 200, 201, 202, 205, 207, 208, 209, 211, 213, 214, 215, 216]

theorem transferred : RawEntry witness split 98840 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98840 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98840 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=98840) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98840+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=98840) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98840 frame ∧
      Highway (fun i => orbit v (98840+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1149
