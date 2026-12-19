import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x894 218 0xe00f01001101201301400000000000000100200300400000100200000000000100200300000000000100000100200000000100000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10748
#last_grid gridRef15x894 runRef15x894

namespace Ref15x894
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 185, 186, 189, 191, 192, 193, 197, 198, 199, 202, 207, 208, 209, 210]
def split : Second.Split 13 := ⟨5,3,12,5,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-23),.east⟩
def schedule := 0xe00f01001101201301400000000000000100200300400000100200000000000100200300000000000100000100200000000100000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 185, 186, 189, 191, 192, 193, 197, 198, 199, 202, 207, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 185, 186, 189, 191, 192, 193, 197, 198, 199, 202, 207, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 10748 (start 17) gridRef15x894 := runRef15x894

theorem grid : Lift.gate 218 15 17 frame split 73778
    (Carrier.stop 218 schedule gridRef15x894) = true := by decide +kernel

theorem entered : Lift.Entry rule 73778 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-26,38,45⟩ 217 17 73778
    (Carrier.stop 218 schedule gridRef15x894) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73778 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73778 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 185, 186, 189, 191, 192, 193, 197, 198, 199, 202, 207, 208, 209, 210]

theorem transferred : RawEntry witness split 73778 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73778 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73778 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73778) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73778+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=73778) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73778 frame ∧
      Highway (fun i => orbit v (73778+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x894
