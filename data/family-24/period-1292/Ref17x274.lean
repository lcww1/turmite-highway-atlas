import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x274 230 0x1000000100000000100200300000000100000100000000100200000100200000000000100000000100200300000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 49 "" 16384 12098
#last_grid gridRef17x274 runRef17x274

namespace Ref17x274
def rule := Lift.literal 229 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 204, 205, 207, 208, 209, 212, 215, 216, 218, 220, 221, 225, 226, 228]
def split : Second.Split 15 := ⟨11,10,13,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,30),.west⟩
def schedule := 0x1000000100000000100200300000000100000100000000100200000100200000000000100000000100200300000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 204, 205, 207, 208, 209, 212, 215, 216, 218, 220, 221, 225, 226, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 204, 205, 207, 208, 209, 212, 215, 216, 218, 220, 221, 225, 226, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 12098 (start 49) gridRef17x274 := runRef17x274

theorem grid : Lift.gate 230 19 49 frame split 106840
    (Carrier.stop 230 schedule gridRef17x274) = true := by decide +kernel

theorem entered : Lift.Entry rule 106840 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-45,-11,55,49⟩ 229 49 106840
    (Carrier.stop 230 schedule gridRef17x274) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106840 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106840 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 204, 205, 207, 208, 209, 212, 215, 216, 218, 220, 221, 225, 226, 228]

theorem transferred : RawEntry witness split 106840 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106840 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106840 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106840) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106840+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=106840) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106840 frame ∧
      Highway (fun i => orbit v (106840+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x274
