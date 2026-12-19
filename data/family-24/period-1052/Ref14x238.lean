import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x238 238 0xd00000100000100200300000000100000100000000000100000100000000000100200300400500000000000000100000000100200000000000000000100200000100000000100200300000000000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 18327
#last_grid gridRef14x238 runRef14x238

namespace Ref14x238
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 188, 192, 193, 195, 198, 199, 200, 201, 202, 205, 206, 208, 209, 210, 211, 217, 218, 219, 221, 223, 224, 225, 227, 229, 230, 234, 236]
def split : Second.Split 12 := ⟨8,3,8,1,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-23),.south⟩
def schedule := 0xd00000100000100200300000000100000100000000000100000100000000000100200300400500000000000000100000000100200000000000000000100200000100000000100200300000000000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 188, 192, 193, 195, 198, 199, 200, 201, 202, 205, 206, 208, 209, 210, 211, 217, 218, 219, 221, 223, 224, 225, 227, 229, 230, 234, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 188, 192, 193, 195, 198, 199, 200, 201, 202, 205, 206, 208, 209, 210, 211, 217, 218, 219, 221, 223, 224, 225, 227, 229, 230, 234, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 18327 (start 21) gridRef14x238 := runRef14x238

theorem grid : Lift.gate 238 19 21 frame split 113335
    (Carrier.stop 238 schedule gridRef14x238) = true := by decide +kernel

theorem entered : Lift.Entry rule 113335 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-30,44,49⟩ 237 21 113335
    (Carrier.stop 238 schedule gridRef14x238) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113335 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113335 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 188, 192, 193, 195, 198, 199, 200, 201, 202, 205, 206, 208, 209, 210, 211, 217, 218, 219, 221, 223, 224, 225, 227, 229, 230, 234, 236]

theorem transferred : RawEntry witness split 113335 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113335 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113335 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=113335) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113335+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=113335) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113335 frame ∧
      Highway (fun i => orbit v (113335+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x238
