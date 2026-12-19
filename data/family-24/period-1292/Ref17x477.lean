import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x477 229 0x1001101201300000000100000000100000000100000100000000000000100200300000000000000000100000100200000100200300000000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 50 "" 16384 11776
#last_grid gridRef17x477 runRef17x477

namespace Ref17x477
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 205, 206, 210, 211, 212, 213, 215, 217, 218, 220, 221, 223, 224]
def split : Second.Split 15 := ⟨2,1,13,10,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,30),.west⟩
def schedule := 0x1001101201300000000100000000100000000100000100000000000000100200300000000000000000100000100200000100200300000000000000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 205, 206, 210, 211, 212, 213, 215, 217, 218, 220, 221, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 205, 206, 210, 211, 212, 213, 215, 217, 218, 220, 221, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 11776 (start 50) gridRef17x477 := runRef17x477

theorem grid : Lift.gate 229 21 50 frame split 115820
    (Carrier.stop 229 schedule gridRef17x477) = true := by decide +kernel

theorem entered : Lift.Entry rule 115820 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-46,-11,56,51⟩ 228 50 115820
    (Carrier.stop 229 schedule gridRef17x477) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115820 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115820 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 191, 192, 193, 197, 200, 202, 203, 204, 205, 206, 210, 211, 212, 213, 215, 217, 218, 220, 221, 223, 224]

theorem transferred : RawEntry witness split 115820 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115820 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115820 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115820) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115820+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=115820) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115820 frame ∧
      Highway (fun i => orbit v (115820+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x477
