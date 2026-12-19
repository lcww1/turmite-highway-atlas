import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x286 197 0xd00000000000100000100000100200000100000100200000000000100200300400000100200300400000100200300400500600000100000100000100000100200300400500600000000100200300400500000100200000000100000000100000000000100200300000000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 12460
#last_grid gridRef14x286 runRef14x286

namespace Ref14x286
def rule := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 139, 142, 148, 149, 156, 158, 160, 162, 169, 174, 179, 180, 181, 184, 186, 189, 191, 193, 194, 195]
def split : Second.Split 12 := ⟨7,10,12,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xd00000000000100000100000100200000100000100200000000000100200300400000100200300400000100200300400500600000100000100000100000100200300400500600000000100200300400500000100200000000100000000100000000000100200300000000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 139, 142, 148, 149, 156, 158, 160, 162, 169, 174, 179, 180, 181, 184, 186, 189, 191, 193, 194, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=196) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 139, 142, 148, 149, 156, 158, 160, 162, 169, 174, 179, 180, 181, 184, 186, 189, 191, 193, 194, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 12460 (start 23) gridRef14x286 := runRef14x286

theorem grid : Lift.gate 197 30 23 frame split 86393
    (Carrier.stop 197 schedule gridRef14x286) = true := by decide +kernel

theorem entered : Lift.Entry rule 86393 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,46,51⟩ 196 23 86393
    (Carrier.stop 197 schedule gridRef14x286) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86393 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86393 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [12, 26, 40, 54, 68, 81, 82, 85, 87, 89, 90, 92, 93, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 115, 116, 119, 120, 121, 122, 123, 125, 126, 127, 131, 132, 133, 135, 136, 138, 139, 142, 148, 149, 156, 158, 160, 162, 169, 174, 179, 180, 181, 184, 186, 189, 191, 193, 194, 195]

theorem transferred : RawEntry witness split 86393 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86393 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86393 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86393) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86393+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86393) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86393 frame ∧
      Highway (fun i => orbit v (86393+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x286
