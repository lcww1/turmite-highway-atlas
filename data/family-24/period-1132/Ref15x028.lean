import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x028 187 0xe00f00000100000100000000000100200300000000100200300400000000100000000000100200000000100200000100200000100200300400000100200000100200300000000000100200300400000100000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 4108
#last_grid gridRef15x028 runRef15x028

namespace Ref15x028
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 139, 140, 141, 145, 148, 153, 156, 159, 160, 163, 164, 165, 167, 168, 173, 174, 178, 179, 180, 182, 184]
def split : Second.Split 13 := ⟨0,2,0,10,9,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xe00f00000100000100000000000100200300000000100200300400000000100000000000100200000000100200000100200000100200300400000100200000100200300000000000100200300400000100000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 139, 140, 141, 145, 148, 153, 156, 159, 160, 163, 164, 165, 167, 168, 173, 174, 178, 179, 180, 182, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 139, 140, 141, 145, 148, 153, 156, 159, 160, 163, 164, 165, 167, 168, 173, 174, 178, 179, 180, 182, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 4108 (start 17) gridRef15x028 := runRef15x028

theorem grid : Lift.gate 187 13 17 frame split 44753
    (Carrier.stop 187 schedule gridRef15x028) = true := by decide +kernel

theorem entered : Lift.Entry rule 44753 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,38,31⟩ 186 17 44753
    (Carrier.stop 187 schedule gridRef15x028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44753 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44753 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 139, 140, 141, 145, 148, 153, 156, 159, 160, 163, 164, 165, 167, 168, 173, 174, 178, 179, 180, 182, 184]

theorem transferred : RawEntry witness split 44753 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44753 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44753 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44753) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44753+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44753) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44753 frame ∧
      Highway (fun i => orbit v (44753+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x028
