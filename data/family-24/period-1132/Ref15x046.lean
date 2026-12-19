import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x046 206 0xe00f01000000100200000000000100200300000000100200000100200000000000100000100200300400500600000100000000000000000000100000100000100000100200000100200300400000100000100000000100000100000000000100200000000100200000100000000000000100200300400000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 8513
#last_grid gridRef15x046 runRef15x046

namespace Ref15x046
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 131, 132, 133, 134, 136, 139, 140, 143, 144, 145, 147, 149, 150, 152, 154, 159, 162, 164, 166, 168, 169, 170, 171, 172, 173, 175, 182, 184, 185, 186, 189, 192, 193, 197, 198, 199, 202]
def split : Second.Split 13 := ⟨0,3,4,10,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01000000100200000000000100200300000000100200000100200000000000100000100200300400500600000100000000000000000000100000100000100000100200000100200300400000100000100000000100000100000000000100200000000100200000100000000000000100200300400000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 131, 132, 133, 134, 136, 139, 140, 143, 144, 145, 147, 149, 150, 152, 154, 159, 162, 164, 166, 168, 169, 170, 171, 172, 173, 175, 182, 184, 185, 186, 189, 192, 193, 197, 198, 199, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 131, 132, 133, 134, 136, 139, 140, 143, 144, 145, 147, 149, 150, 152, 154, 159, 162, 164, 166, 168, 169, 170, 171, 172, 173, 175, 182, 184, 185, 186, 189, 192, 193, 197, 198, 199, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 8513 (start 18) gridRef15x046 := runRef15x046

theorem grid : Lift.gate 206 13 18 frame split 62827
    (Carrier.stop 206 schedule gridRef15x046) = true := by decide +kernel

theorem entered : Lift.Entry rule 62827 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,45,35⟩ 205 18 62827
    (Carrier.stop 206 schedule gridRef15x046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62827 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62827 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 131, 132, 133, 134, 136, 139, 140, 143, 144, 145, 147, 149, 150, 152, 154, 159, 162, 164, 166, 168, 169, 170, 171, 172, 173, 175, 182, 184, 185, 186, 189, 192, 193, 197, 198, 199, 202]

theorem transferred : RawEntry witness split 62827 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62827 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62827 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62827) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62827+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=62827) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62827 frame ∧
      Highway (fun i => orbit v (62827+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x046
