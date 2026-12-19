import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x706 219 0xd00000100000000100000100000100000100200000000100000100200300000100000000100000000000000000000100200000000000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 19102
#last_grid gridRef14x706 runRef14x706

namespace Ref14x706
def rule := Lift.literal 218 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 188, 189, 190, 191, 192, 193, 195, 196, 198, 202, 204, 205, 208, 210, 212, 214, 215, 217]
def split : Second.Split 12 := ⟨4,10,4,5,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-22),.south⟩
def schedule := 0xd00000100000000100000100000100000100200000000100000100200300000100000000100000000000000000000100200000000000100200000100200000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 188, 189, 190, 191, 192, 193, 195, 196, 198, 202, 204, 205, 208, 210, 212, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=218) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 188, 189, 190, 191, 192, 193, 195, 196, 198, 202, 204, 205, 208, 210, 212, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 19102 (start 23) gridRef14x706 := runRef14x706

theorem grid : Lift.gate 219 19 23 frame split 134077
    (Carrier.stop 219 schedule gridRef14x706) = true := by decide +kernel

theorem entered : Lift.Entry rule 134077 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-29,45,54⟩ 218 23 134077
    (Carrier.stop 219 schedule gridRef14x706) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134077 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134077 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 180, 183, 184, 185, 188, 189, 190, 191, 192, 193, 195, 196, 198, 202, 204, 205, 208, 210, 212, 214, 215, 217]

theorem transferred : RawEntry witness split 134077 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134077 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134077 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=134077) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134077+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=134077) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134077 frame ∧
      Highway (fun i => orbit v (134077+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x706
