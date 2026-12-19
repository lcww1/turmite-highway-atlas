import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x121 214 0xe00000100000100200300400000000100000000000000000000000000000000000100200300000100000100000000000000100000000000100200300000100200000000100000000000100200000100200000100200300000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7570
#last_grid gridRef15x121 runRef15x121

namespace Ref15x121
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 159, 162, 165, 166, 167, 169, 170, 173, 177, 178, 179, 181, 182, 183, 184, 186, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 205, 210, 212]
def split : Second.Split 13 := ⟨0,8,9,10,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000100000100200300400000000100000000000000000000000000000000000100200300000100000100000000000000100000000000100200300000100200000000100000000000100200000100200000100200300000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 159, 162, 165, 166, 167, 169, 170, 173, 177, 178, 179, 181, 182, 183, 184, 186, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 205, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 159, 162, 165, 166, 167, 169, 170, 173, 177, 178, 179, 181, 182, 183, 184, 186, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 205, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 7570 (start 17) gridRef15x121 := runRef15x121

theorem grid : Lift.gate 214 14 17 frame split 56805
    (Carrier.stop 214 schedule gridRef15x121) = true := by decide +kernel

theorem entered : Lift.Entry rule 56805 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,37,36⟩ 213 17 56805
    (Carrier.stop 214 schedule gridRef15x121) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56805 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56805 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 159, 162, 165, 166, 167, 169, 170, 173, 177, 178, 179, 181, 182, 183, 184, 186, 188, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 205, 210, 212]

theorem transferred : RawEntry witness split 56805 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56805 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56805 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56805) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56805+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56805) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56805 frame ∧
      Highway (fun i => orbit v (56805+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x121
