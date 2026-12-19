import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x854 245 0xe00f00000100200300000000000000100200000000000100200300000000100200300000100000100200000100000100200000100000100000100000100200000100200300400000100000000100200000100000000000000000100200000000000100000000000000100000100200000100200000100200300400000000100000000000100000100000000000100200000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 6601
#last_grid gridRef15x854 runRef15x854

namespace Ref15x854
def rule := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 155, 157, 158, 159, 161, 162, 167, 170, 173, 175, 176, 177, 178, 180, 181, 182, 185, 186, 187, 188, 189, 191, 194, 195, 197, 202, 205, 207, 209, 211, 214, 216, 219, 221, 225, 226, 230, 231, 232, 235, 236, 237, 238, 242]
def split : Second.Split 13 := ⟨5,10,13,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000100200300000000000000100200000000000100200300000000100200300000100000100200000100000100200000100000100000100000100200000100200300400000100000000100200000100000000000000000100200000000000100000000000000100000100200000100200000100200300400000000100000000000100000100000000000100200000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 155, 157, 158, 159, 161, 162, 167, 170, 173, 175, 176, 177, 178, 180, 181, 182, 185, 186, 187, 188, 189, 191, 194, 195, 197, 202, 205, 207, 209, 211, 214, 216, 219, 221, 225, 226, 230, 231, 232, 235, 236, 237, 238, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=244) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 155, 157, 158, 159, 161, 162, 167, 170, 173, 175, 176, 177, 178, 180, 181, 182, 185, 186, 187, 188, 189, 191, 194, 195, 197, 202, 205, 207, 209, 211, 214, 216, 219, 221, 225, 226, 230, 231, 232, 235, 236, 237, 238, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 6601 (start 15) gridRef15x854 := runRef15x854

theorem grid : Lift.gate 245 13 15 frame split 55283
    (Carrier.stop 245 schedule gridRef15x854) = true := by decide +kernel

theorem entered : Lift.Entry rule 55283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,37,36⟩ 244 15 55283
    (Carrier.stop 245 schedule gridRef15x854) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55283 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 151, 152, 153, 155, 157, 158, 159, 161, 162, 167, 170, 173, 175, 176, 177, 178, 180, 181, 182, 185, 186, 187, 188, 189, 191, 194, 195, 197, 202, 205, 207, 209, 211, 214, 216, 219, 221, 225, 226, 230, 231, 232, 235, 236, 237, 238, 242]

theorem transferred : RawEntry witness split 55283 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55283 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55283+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=55283) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55283 frame ∧
      Highway (fun i => orbit v (55283+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x854
