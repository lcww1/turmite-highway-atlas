import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x632 214 0xf01001100000000100000100200300000100200300400000100000100200300000000000000000000000000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 16087
#last_grid gridRef16x632 runRef16x632

namespace Ref16x632
def rule := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 186, 187, 188, 189, 190, 191, 192, 196, 198, 203, 207, 209, 210]
def split : Second.Split 14 := ⟨3,3,2,8,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,16),.east⟩
def schedule := 0xf01001100000000100000100200300000100200300400000100000100200300000000000000000000000000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 186, 187, 188, 189, 190, 191, 192, 196, 198, 203, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=213) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 186, 187, 188, 189, 190, 191, 192, 196, 198, 203, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 16087 (start 24) gridRef16x632 := runRef16x632

theorem grid : Lift.gate 214 42 24 frame split 126496
    (Carrier.stop 214 schedule gridRef16x632) = true := by decide +kernel

theorem entered : Lift.Entry rule 126496 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,50,45⟩ 213 24 126496
    (Carrier.stop 214 schedule gridRef16x632) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 126496 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 126496 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 186, 187, 188, 189, 190, 191, 192, 196, 198, 203, 207, 209, 210]

theorem transferred : RawEntry witness split 126496 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 126496 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 126496 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=126496) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (126496+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=126496) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 126496 frame ∧
      Highway (fun i => orbit v (126496+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x632
