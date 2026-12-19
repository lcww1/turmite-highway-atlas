import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x418 222 0x1000000100000000100000000100000100200300000000100000100200000100000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 49 "" 16384 10068
#last_grid gridRef17x418 runRef17x418

namespace Ref17x418
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 205, 207, 208, 212, 214, 215, 217, 218, 220]
def split : Second.Split 15 := ⟨11,1,13,1,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,30),.west⟩
def schedule := 0x1000000100000000100000000100000100200300000000100000100200000100000000000100000000100200300400000000100000100000100000000100200000000000100000100000000100000100000100200300000100000000000000000100200300000000100200000100000100000000000100000000000000000100000100000100200000000000100000000000000100200000100200000100000000000100000100000100200300400500000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 205, 207, 208, 212, 214, 215, 217, 218, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 205, 207, 208, 212, 214, 215, 217, 218, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 10068 (start 49) gridRef17x418 := runRef17x418

theorem grid : Lift.gate 222 16 49 frame split 96620
    (Carrier.stop 222 schedule gridRef17x418) = true := by decide +kernel

theorem entered : Lift.Entry rule 96620 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-45,-11,55,46⟩ 221 49 96620
    (Carrier.stop 222 schedule gridRef17x418) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96620 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96620 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [15, 32, 49, 66, 83, 99, 100, 102, 104, 110, 112, 114, 115, 116, 118, 121, 124, 125, 126, 127, 129, 130, 131, 134, 136, 138, 139, 140, 141, 142, 144, 145, 146, 148, 150, 153, 154, 158, 159, 160, 161, 162, 164, 168, 170, 172, 173, 175, 177, 178, 179, 182, 183, 185, 187, 189, 190, 195, 196, 198, 199, 200, 202, 205, 207, 208, 212, 214, 215, 217, 218, 220]

theorem transferred : RawEntry witness split 96620 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96620 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96620 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96620) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96620+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96620) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96620 frame ∧
      Highway (fun i => orbit v (96620+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x418
