import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x425 226 0xd00000100200300400000000100200000100200300400000100200300000100200000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 12598
#last_grid gridRef14x425 runRef14x425

namespace Ref14x425
def rule := Lift.literal 225 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 210, 215, 218, 219, 224]
def split : Second.Split 12 := ⟨2,10,9,7,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xd00000100200300400000000100200000100200300400000100200300000100200000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 210, 215, 218, 219, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 210, 215, 218, 219, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 12598 (start 25) gridRef14x425 := runRef14x425

theorem grid : Lift.gate 226 14 25 frame split 81905
    (Carrier.stop 226 schedule gridRef14x425) = true := by decide +kernel

theorem entered : Lift.Entry rule 81905 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,45,41⟩ 225 25 81905
    (Carrier.stop 226 schedule gridRef14x425) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81905 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81905 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 210, 215, 218, 219, 224]

theorem transferred : RawEntry witness split 81905 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81905 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81905 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81905) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81905+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81905) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81905 frame ∧
      Highway (fun i => orbit v (81905+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x425
