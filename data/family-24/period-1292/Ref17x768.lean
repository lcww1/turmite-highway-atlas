import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x768 220 0x1000000100000100200300000100200300400000000000100000000100200000000100000100000100200000100000100200000100200000000100000100000000000100000100000100200300400000000000100200000000100200300000100000000000100000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5888
#last_grid gridRef17x768 runRef17x768

namespace Ref17x768
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 155, 157, 161, 162, 165, 166, 167, 172, 174, 176, 177, 178, 180, 182, 183, 186, 189, 191, 194, 196, 198, 199, 202, 203, 205, 206, 207, 212, 216, 218]
def split : Second.Split 15 := ⟨9,7,15,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000100000100200300000100200300400000000000100000000100200000000100000100000100200000100000100200000100200000000100000100000000000100000100000100200300400000000000100200000000100200300000100000000000100000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 155, 157, 161, 162, 165, 166, 167, 172, 174, 176, 177, 178, 180, 182, 183, 186, 189, 191, 194, 196, 198, 199, 202, 203, 205, 206, 207, 212, 216, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 155, 157, 161, 162, 165, 166, 167, 172, 174, 176, 177, 178, 180, 182, 183, 186, 189, 191, 194, 196, 198, 199, 202, 203, 205, 206, 207, 212, 216, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 5888 (start 23) gridRef17x768 := runRef17x768

theorem grid : Lift.gate 220 23 23 frame split 49021
    (Carrier.stop 220 schedule gridRef17x768) = true := by decide +kernel

theorem entered : Lift.Entry rule 49021 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,41,32⟩ 219 23 49021
    (Carrier.stop 220 schedule gridRef17x768) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49021 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49021 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 155, 157, 161, 162, 165, 166, 167, 172, 174, 176, 177, 178, 180, 182, 183, 186, 189, 191, 194, 196, 198, 199, 202, 203, 205, 206, 207, 212, 216, 218]

theorem transferred : RawEntry witness split 49021 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49021 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49021 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49021) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49021+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49021) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49021 frame ∧
      Highway (fun i => orbit v (49021+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x768
