import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x145 228 0xd00e00f01001101201300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200000000100200000100000100000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 19378
#last_grid gridRef14x145 runRef14x145

namespace Ref14x145
def rule := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 189, 190, 193, 206, 220]
def split : Second.Split 12 := ⟨8,10,10,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-27),.east⟩
def schedule := 0xd00e00f01001101201300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200000000100200000100000100000100000100200000000100000000100200000000100200300000100000100200000000000000000000100200300000100200300400500600700800000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 189, 190, 193, 206, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=227) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 189, 190, 193, 206, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 19378 (start 27) gridRef14x145 := runRef14x145

theorem grid : Lift.gate 228 15 27 frame split 143274
    (Carrier.stop 228 schedule gridRef14x145) = true := by decide +kernel

theorem entered : Lift.Entry rule 143274 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-30,53,70⟩ 227 27 143274
    (Carrier.stop 228 schedule gridRef14x145) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 143274 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 143274 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [12, 26, 40, 54, 68, 81, 82, 85, 86, 87, 88, 89, 90, 91, 93, 96, 98, 99, 100, 102, 106, 107, 109, 110, 111, 123, 136, 137, 139, 140, 142, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 173, 174, 176, 177, 180, 182, 184, 186, 189, 190, 193]

theorem transferred : RawEntry witness split 143274 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 143274 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 143274 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=143274) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (143274+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=143274) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 143274 frame ∧
      Highway (fun i => orbit v (143274+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x145
