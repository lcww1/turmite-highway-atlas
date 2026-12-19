import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x220 215 0xd00e00f01001101201300000100000000100000000100000100000100200000100000000100200300000000000100200000000000000000100200300400500600700000100200300400000000100200300400000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 10875
#last_grid gridRef14x220 runRef14x220

namespace Ref14x220
def rule := Lift.literal 214 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 164, 165, 170, 178, 179, 180, 181, 182, 185, 186, 187, 191, 192, 194, 197, 199, 201, 202, 204, 205, 207]
def split : Second.Split 12 := ⟨1,5,12,8,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xd00e00f01001101201300000100000000100000000100000100000100200000100000000100200300000000000100200000000000000000100200300400500600700000100200300400000000100200300400000100200300000100000000000000100200000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 164, 165, 170, 178, 179, 180, 181, 182, 185, 186, 187, 191, 192, 194, 197, 199, 201, 202, 204, 205, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 164, 165, 170, 178, 179, 180, 181, 182, 185, 186, 187, 191, 192, 194, 197, 199, 201, 202, 204, 205, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 10875 (start 24) gridRef14x220 := runRef14x220

theorem grid : Lift.gate 215 32 24 frame split 86296
    (Carrier.stop 215 schedule gridRef14x220) = true := by decide +kernel

theorem entered : Lift.Entry rule 86296 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-28,45,47⟩ 214 24 86296
    (Carrier.stop 215 schedule gridRef14x220) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86296 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86296 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 150, 151, 152, 153, 155, 159, 164, 165, 170, 178, 179, 180, 181, 182, 185, 186, 187, 191, 192, 194, 197, 199, 201, 202, 204, 205, 207]

theorem transferred : RawEntry witness split 86296 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86296 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86296 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86296) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86296+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86296) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86296 frame ∧
      Highway (fun i => orbit v (86296+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x220
