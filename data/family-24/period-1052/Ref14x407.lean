import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x407 242 0xd00e00f01000000100200300400000100200000100000000000000000000000000100200000000100000100200000000100000100200300000000000000000000000000100000100200000100000100200300000100200000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 12794
#last_grid gridRef14x407 runRef14x407

namespace Ref14x407
def rule := Lift.literal 241 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 186, 190, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204, 208, 210, 211, 214, 216, 217, 220, 221, 222, 223, 224, 225, 226, 227, 229, 232, 237]
def split : Second.Split 12 := ⟨2,9,4,7,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-22),.south⟩
def schedule := 0xd00e00f01000000100200300400000100200000100000000000000000000000000100200000000100000100200000000100000100200300000000000000000000000000100000100200000100000100200300000100200000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 186, 190, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204, 208, 210, 211, 214, 216, 217, 220, 221, 222, 223, 224, 225, 226, 227, 229, 232, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=241) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 186, 190, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204, 208, 210, 211, 214, 216, 217, 220, 221, 222, 223, 224, 225, 226, 227, 229, 232, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 12794 (start 21) gridRef14x407 := runRef14x407

theorem grid : Lift.gate 242 17 21 frame split 99561
    (Carrier.stop 242 schedule gridRef14x407) = true := by decide +kernel

theorem entered : Lift.Entry rule 99561 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-27,43,51⟩ 241 21 99561
    (Carrier.stop 242 schedule gridRef14x407) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99561 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99561 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 186, 190, 192, 195, 197, 198, 199, 200, 201, 202, 203, 204, 208, 210, 211, 214, 216, 217, 220, 221, 222, 223, 224, 225, 226, 227, 229, 232, 237]

theorem transferred : RawEntry witness split 99561 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99561 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99561 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99561) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99561+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99561) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99561 frame ∧
      Highway (fun i => orbit v (99561+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x407
