import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x476 232 0xd00000100200000000000000100000100200000000000000000100000000100200300400000100200000100200000000100000000100200000100000100000100200300000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 18163
#last_grid gridRef14x476 runRef14x476

namespace Ref14x476
def rule := Lift.literal 231 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 190, 192, 194, 197, 198, 200, 201, 204, 207, 212, 213, 215, 216, 217, 218, 219, 222, 224, 225, 226, 227, 230]
def split : Second.Split 12 := ⟨3,3,8,6,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-23),.south⟩
def schedule := 0xd00000100200000000000000100000100200000000000000000100000000100200300400000100200000100200000000100000000100200000100000100000100200300000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 190, 192, 194, 197, 198, 200, 201, 204, 207, 212, 213, 215, 216, 217, 218, 219, 222, 224, 225, 226, 227, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=231) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 190, 192, 194, 197, 198, 200, 201, 204, 207, 212, 213, 215, 216, 217, 218, 219, 222, 224, 225, 226, 227, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 18163 (start 21) gridRef14x476 := runRef14x476

theorem grid : Lift.gate 232 19 21 frame split 113331
    (Carrier.stop 232 schedule gridRef14x476) = true := by decide +kernel

theorem entered : Lift.Entry rule 113331 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-30,44,49⟩ 231 21 113331
    (Carrier.stop 232 schedule gridRef14x476) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113331 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113331 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 190, 192, 194, 197, 198, 200, 201, 204, 207, 212, 213, 215, 216, 217, 218, 219, 222, 224, 225, 226, 227, 230]

theorem transferred : RawEntry witness split 113331 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113331 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113331 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=113331) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113331+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=113331) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113331 frame ∧
      Highway (fun i => orbit v (113331+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x476
