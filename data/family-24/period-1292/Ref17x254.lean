import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x254 220 0x1000000000000100200300400000100000000000000000100000100200300400500600000000100200300400000100200300400500600700800000100200300000000000000000100200000000100000100200000000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 15644
#last_grid gridRef17x254 runRef17x254

namespace Ref17x254
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 164, 167, 169, 170, 173, 174, 175, 176, 177, 181, 190, 195, 196, 203, 205, 206, 207, 208, 209, 211, 216, 217, 218]
def split : Second.Split 15 := ⟨1,1,14,11,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1000000000000100200300400000100000000000000000100000100200300400500600000000100200300400000100200300400500600700800000100200300000000000000000100200000000100000100200000000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 164, 167, 169, 170, 173, 174, 175, 176, 177, 181, 190, 195, 196, 203, 205, 206, 207, 208, 209, 211, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 164, 167, 169, 170, 173, 174, 175, 176, 177, 181, 190, 195, 196, 203, 205, 206, 207, 208, 209, 211, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 15644 (start 27) gridRef17x254 := runRef17x254

theorem grid : Lift.gate 220 19 27 frame split 103254
    (Carrier.stop 220 schedule gridRef17x254) = true := by decide +kernel

theorem entered : Lift.Entry rule 103254 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-16,48,42⟩ 219 27 103254
    (Carrier.stop 220 schedule gridRef17x254) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103254 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103254 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 164, 167, 169, 170, 173, 174, 175, 176, 177, 181, 190, 195, 196, 203, 205, 206, 207, 208, 209, 211, 216, 217, 218]

theorem transferred : RawEntry witness split 103254 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103254 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103254 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103254) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103254+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=103254) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103254 frame ∧
      Highway (fun i => orbit v (103254+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x254
