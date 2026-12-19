import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x464 216 0xe00f01001101200000000000100000000000000000100000100000000100000100200000000000100200000100000100200000100000100000100000100200000100000100000000000000100000100000100000100200000100000000100200000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 61 "" 16384 24744
#last_grid gridRef15x464 runRef15x464

namespace Ref15x464
def rule := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 94, 97, 100, 101, 102, 104, 107, 110, 111, 116, 117, 119, 126, 127, 129, 130, 134, 136, 137, 141, 145, 148, 150, 151, 154, 155, 157, 160, 162, 164, 166, 167, 168, 169, 171, 173, 176, 178, 180, 182, 185, 187, 190, 191, 192, 195, 197, 198, 200, 202, 203, 204, 205, 206, 208, 209, 210]
def split : Second.Split 13 := ⟨2,9,2,8,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-51,-14),.south⟩
def schedule := 0xe00f01001101200000000000100000000000000000100000100000000100000100200000000000100200000100000100200000100000100000100000100200000100000100000000000000100000100000100000100200000100000000100200000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 94, 97, 100, 101, 102, 104, 107, 110, 111, 116, 117, 119, 126, 127, 129, 130, 134, 136, 137, 141, 145, 148, 150, 151, 154, 155, 157, 160, 162, 164, 166, 167, 168, 169, 171, 173, 176, 178, 180, 182, 185, 187, 190, 191, 192, 195, 197, 198, 200, 202, 203, 204, 205, 206, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 94, 97, 100, 101, 102, 104, 107, 110, 111, 116, 117, 119, 126, 127, 129, 130, 134, 136, 137, 141, 145, 148, 150, 151, 154, 155, 157, 160, 162, 164, 166, 167, 168, 169, 171, 173, 176, 178, 180, 182, 185, 187, 190, 191, 192, 195, 197, 198, 200, 202, 203, 204, 205, 206, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 24744 (start 61) gridRef15x464 := runRef15x464

theorem grid : Lift.gate 216 20 61 frame split 202057
    (Carrier.stop 216 schedule gridRef15x464) = true := by decide +kernel

theorem entered : Lift.Entry rule 202057 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-57,-22,82,64⟩ 215 61 202057
    (Carrier.stop 216 schedule gridRef15x464) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 202057 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 202057 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 94, 97, 100, 101, 102, 104, 107, 110, 111, 116, 117, 119, 126, 127, 129, 130, 134, 136, 137, 141, 145, 148, 150, 151, 154, 155, 157, 160, 162, 164, 166, 167, 168, 169, 171, 173, 176, 178, 180, 182, 185, 187, 190, 191, 192, 195, 197, 198, 200, 202, 203, 204, 205, 206, 208, 209, 210]

theorem transferred : RawEntry witness split 202057 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 202057 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 202057 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=202057) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (202057+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=202057) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 202057 frame ∧
      Highway (fun i => orbit v (202057+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x464
