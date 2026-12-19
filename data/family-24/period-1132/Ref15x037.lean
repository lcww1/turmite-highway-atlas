import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x037 220 0xe00000000000000100200300000000100200000100200000000000100200300400000100000000000100200000000100000100200300000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 8147
#last_grid gridRef15x037 runRef15x037

namespace Ref15x037
def rule := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 202, 203, 204, 207, 210, 211, 215, 216, 217, 218]
def split : Second.Split 13 := ⟨10,9,4,0,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000000000100200300000000100200000100200000000000100200300400000100000000000100200000000100000100200300000000000100200300400000100000000000000100000000000000000100200300400500000000100000000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 202, 203, 204, 207, 210, 211, 215, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 202, 203, 204, 207, 210, 211, 215, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 8147 (start 18) gridRef15x037 := runRef15x037

theorem grid : Lift.gate 220 13 18 frame split 61095
    (Carrier.stop 220 schedule gridRef15x037) = true := by decide +kernel

theorem entered : Lift.Entry rule 61095 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,40,34⟩ 219 18 61095
    (Carrier.stop 220 schedule gridRef15x037) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61095 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61095 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 156, 158, 159, 165, 166, 167, 168, 169, 171, 172, 173, 174, 176, 181, 182, 183, 187, 189, 190, 193, 194, 195, 197, 202, 203, 204, 207, 210, 211, 215, 216, 217, 218]

theorem transferred : RawEntry witness split 61095 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61095 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61095 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61095) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61095+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61095) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61095 frame ∧
      Highway (fun i => orbit v (61095+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x037
