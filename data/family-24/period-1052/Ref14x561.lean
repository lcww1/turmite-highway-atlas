import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x561 189 0xd00000000000000100200300000000100000100000000100000100200300400000100200000100000100000100200000100200300400000000000100000100000100000100000100200000000000100200300400000000100200000100200000000000100000000000100200000000000000000000000000100200000000100200300400500000100200300400500600700800900000100200300400000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 15310
#last_grid gridRef14x561 runRef14x561

namespace Ref14x561
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 84, 89, 99, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 123, 124, 125, 128, 131, 132, 137, 138, 139, 142, 144, 146, 148, 150, 151, 152, 157, 160, 162, 164, 167, 172, 174, 175, 177, 179, 180, 184, 185, 186, 187]
def split : Second.Split 12 := ⟨6,0,10,3,10,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xd00000000000000100200300000000100000100000000100000100200300400000100200000100000100000100200000100200300400000000000100000100000100000100000100200000000000100200300400000000100200000100200000000000100000000000100200000000000000000000000000100200000000100200300400500000100200300400500600700800900000100200300400000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 89, 99, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 123, 124, 125, 128, 131, 132, 137, 138, 139, 142, 144, 146, 148, 150, 151, 152, 157, 160, 162, 164, 167, 172, 174, 175, 177, 179, 180, 184, 185, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 89, 99, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 123, 124, 125, 128, 131, 132, 137, 138, 139, 142, 144, 146, 148, 150, 151, 152, 157, 160, 162, 164, 167, 172, 174, 175, 177, 179, 180, 184, 185, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 15310 (start 21) gridRef14x561 := runRef14x561

theorem grid : Lift.gate 189 32 21 frame split 136253
    (Carrier.stop 189 schedule gridRef14x561) = true := by decide +kernel

theorem entered : Lift.Entry rule 136253 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-32,57,65⟩ 188 21 136253
    (Carrier.stop 189 schedule gridRef14x561) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 136253 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 136253 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [12, 26, 40, 54, 68, 81, 82, 84, 89, 99, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 121, 123, 124, 125, 128, 131, 132, 137, 138, 139, 142, 144, 146, 148, 150, 151, 152, 157, 160, 162, 164, 167, 172, 174, 175, 177, 179, 180, 184, 185, 186, 187]

theorem transferred : RawEntry witness split 136253 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 136253 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 136253 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=136253) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (136253+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=136253) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 136253 frame ∧
      Highway (fun i => orbit v (136253+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x561
