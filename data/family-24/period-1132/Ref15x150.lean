import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x150 235 0xe00f00000000100200300000000100200300000000000100000000000000100000100000000000100000100000100000100000100200000100200000100200000000100000100000100200000000100000000000000000000100000100000100200000000100200000100200000100000100000100000100000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 14465
#last_grid gridRef15x150 runRef15x150

namespace Ref15x150
def rule := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 168, 169, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 187, 189, 191, 192, 195, 198, 201, 203, 205, 207, 209, 210, 211, 213, 215, 216, 217, 218, 220, 221, 222, 226, 227, 231, 232]
def split : Second.Split 13 := ⟨0,10,10,10,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f00000000100200300000000100200300000000000100000000000000100000100000000000100000100000100000100000100200000100200000100200000000100000100000100200000000100000000000000000000100000100000100200000000100200000100200000100000100000100000100000000100200300400500000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 168, 169, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 187, 189, 191, 192, 195, 198, 201, 203, 205, 207, 209, 210, 211, 213, 215, 216, 217, 218, 220, 221, 222, 226, 227, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 168, 169, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 187, 189, 191, 192, 195, 198, 201, 203, 205, 207, 209, 210, 211, 213, 215, 216, 217, 218, 220, 221, 222, 226, 227, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 14465 (start 20) gridRef15x150 := runRef15x150

theorem grid : Lift.gate 235 17 20 frame split 100255
    (Carrier.stop 235 schedule gridRef15x150) = true := by decide +kernel

theorem entered : Lift.Entry rule 100255 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,48,49⟩ 234 20 100255
    (Carrier.stop 235 schedule gridRef15x150) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100255 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100255 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 153, 154, 156, 158, 160, 162, 165, 168, 169, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 187, 189, 191, 192, 195, 198, 201, 203, 205, 207, 209, 210, 211, 213, 215, 216, 217, 218, 220, 221, 222, 226, 227, 231, 232]

theorem transferred : RawEntry witness split 100255 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100255 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100255 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100255) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100255+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100255) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100255 frame ∧
      Highway (fun i => orbit v (100255+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x150
