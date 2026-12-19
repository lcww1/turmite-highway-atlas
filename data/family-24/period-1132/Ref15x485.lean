import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x485 203 0xe00000100200000000000000100200300400000100000000000100000100000000100000100000000000100200000100200000000100000100200300000000100000100200300000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 8876
#last_grid gridRef15x485 runRef15x485

namespace Ref15x485
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 166, 168, 169, 172, 175, 176, 177, 179, 181, 182, 184, 186, 187, 188, 190, 195, 196, 197, 198, 201]
def split : Second.Split 13 := ⟨2,10,9,8,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00000100200000000000000100200300400000100000000000100000100000000100000100000000000100200000100200000000100000100200300000000100000100200300000000000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 166, 168, 169, 172, 175, 176, 177, 179, 181, 182, 184, 186, 187, 188, 190, 195, 196, 197, 198, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 166, 168, 169, 172, 175, 176, 177, 179, 181, 182, 184, 186, 187, 188, 190, 195, 196, 197, 198, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 8876 (start 16) gridRef15x485 := runRef15x485

theorem grid : Lift.gate 203 16 16 frame split 61121
    (Carrier.stop 203 schedule gridRef15x485) = true := by decide +kernel

theorem entered : Lift.Entry rule 61121 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,37,35⟩ 202 16 61121
    (Carrier.stop 203 schedule gridRef15x485) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61121 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61121 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 154, 155, 159, 161, 162, 166, 168, 169, 172, 175, 176, 177, 179, 181, 182, 184, 186, 187, 188, 190, 195, 196, 197, 198, 201]

theorem transferred : RawEntry witness split 61121 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61121 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61121 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61121) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61121+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61121) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61121 frame ∧
      Highway (fun i => orbit v (61121+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x485
