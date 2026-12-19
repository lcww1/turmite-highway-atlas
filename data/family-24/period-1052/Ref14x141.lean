import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x141 190 0xd00e00000000100200300000100200000100200000100000100200000000100000000000100200000000100000000100200300000100000000100200300000100200000000000000100200000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 4989
#last_grid gridRef14x141 runRef14x141

namespace Ref14x141
def rule := Lift.literal 189 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 142, 143, 144, 145, 148, 152, 153, 155, 159, 160, 162, 163, 166, 167, 168, 170, 171, 174, 176, 179, 182, 186, 187]
def split : Second.Split 12 := ⟨0,10,11,9,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xd00e00000000100200300000100200000100200000100000100200000000100000000000100200000000100000000100200300000100000000100200300000100200000000000000100200000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 142, 143, 144, 145, 148, 152, 153, 155, 159, 160, 162, 163, 166, 167, 168, 170, 171, 174, 176, 179, 182, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=189) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 142, 143, 144, 145, 148, 152, 153, 155, 159, 160, 162, 163, 166, 167, 168, 170, 171, 174, 176, 179, 182, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 4989 (start 21) gridRef14x141 := runRef14x141

theorem grid : Lift.gate 190 19 21 frame split 48116
    (Carrier.stop 190 schedule gridRef14x141) = true := by decide +kernel

theorem entered : Lift.Entry rule 48116 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,40,30⟩ 189 21 48116
    (Carrier.stop 190 schedule gridRef14x141) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48116 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48116 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 142, 143, 144, 145, 148, 152, 153, 155, 159, 160, 162, 163, 166, 167, 168, 170, 171, 174, 176, 179, 182, 186, 187]

theorem transferred : RawEntry witness split 48116 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48116 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48116 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48116) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48116+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=48116) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48116 frame ∧
      Highway (fun i => orbit v (48116+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x141
