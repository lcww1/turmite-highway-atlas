import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x398 215 0xd00000000000000100200000000100200000000100000100200300000100200300000000000100200000100000000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 12587
#last_grid gridRef14x398 runRef14x398

namespace Ref14x398
def rule := Lift.literal 214 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 185, 187, 190, 191, 192, 196, 200, 202, 203, 206, 207, 210, 211, 212, 213]
def split : Second.Split 12 := ⟨2,8,8,7,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-23),.south⟩
def schedule := 0xd00000000000000100200000000100200000000100000100200300000100200300000000000100200000100000000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 185, 187, 190, 191, 192, 196, 200, 202, 203, 206, 207, 210, 211, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 185, 187, 190, 191, 192, 196, 200, 202, 203, 206, 207, 210, 211, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 12587 (start 21) gridRef14x398 := runRef14x398

theorem grid : Lift.gate 215 17 21 frame split 88615
    (Carrier.stop 215 schedule gridRef14x398) = true := by decide +kernel

theorem entered : Lift.Entry rule 88615 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-28,41,44⟩ 214 21 88615
    (Carrier.stop 215 schedule gridRef14x398) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88615 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88615 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 185, 187, 190, 191, 192, 196, 200, 202, 203, 206, 207, 210, 211, 212, 213]

theorem transferred : RawEntry witness split 88615 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88615 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88615 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=88615) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88615+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=88615) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88615 frame ∧
      Highway (fun i => orbit v (88615+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x398
