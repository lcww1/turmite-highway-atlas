import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x825 208 0xe00000100200000100000000000000000100200300000000100000000000100000100200000000000100200000100000000100000000100000000100000000000100000000000000100200300000000100200000000000100000000000000100200300000100000000100000100000000100200000000000000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 14143
#last_grid gridRef15x825 runRef15x825

namespace Ref15x825
def rule := Lift.literal 207 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 136, 138, 139, 141, 145, 146, 147, 148, 150, 151, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 169, 170, 172, 173, 175, 176, 178, 181, 182, 183, 186, 188, 189, 190, 192, 193, 197, 198, 199, 200, 201, 203, 206]
def split : Second.Split 13 := ⟨4,10,13,6,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200000100000000000000000100200300000000100000000000100000100200000000000100200000100000000100000000100000000100000000000100000000000000100200300000000100200000000000100000000000000100200300000100000000100000100000000100200000000000000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 136, 138, 139, 141, 145, 146, 147, 148, 150, 151, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 169, 170, 172, 173, 175, 176, 178, 181, 182, 183, 186, 188, 189, 190, 192, 193, 197, 198, 199, 200, 201, 203, 206]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=207) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 136, 138, 139, 141, 145, 146, 147, 148, 150, 151, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 169, 170, 172, 173, 175, 176, 178, 181, 182, 183, 186, 188, 189, 190, 192, 193, 197, 198, 199, 200, 201, 203, 206]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 14143 (start 30) gridRef15x825 := runRef15x825

theorem grid : Lift.gate 208 13 30 frame split 135655
    (Carrier.stop 208 schedule gridRef15x825) = true := by decide +kernel

theorem entered : Lift.Entry rule 135655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-18,58,50⟩ 207 30 135655
    (Carrier.stop 208 schedule gridRef15x825) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 135655 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 135655 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 136, 138, 139, 141, 145, 146, 147, 148, 150, 151, 152, 155, 156, 160, 161, 162, 163, 165, 166, 167, 169, 170, 172, 173, 175, 176, 178, 181, 182, 183, 186, 188, 189, 190, 192, 193, 197, 198, 199, 200, 201, 203, 206]

theorem transferred : RawEntry witness split 135655 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 135655 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 135655 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=135655) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (135655+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=135655) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 135655 frame ∧
      Highway (fun i => orbit v (135655+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x825
