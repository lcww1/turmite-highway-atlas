import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x704 220 0xd00000000000000100000100200000000100000100000100200000000100200000100000100200300000100000000100000100200300000100000000000100200000100200000000000000000000100200300000100200300000000100200000000100200300000000100000100000000100200000100200300000000000100000000000000100200300400000100000000000100000000000100000100000000000100000000000000100200300400000000000000000000100000000000100000100200000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 26434
#last_grid gridRef14x704 runRef14x704

namespace Ref14x704
def rule := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 181, 183, 187, 189, 190, 192, 196, 198, 201, 202, 205, 207, 209, 210, 213, 215, 216, 217, 218]
def split : Second.Split 12 := ⟨4,10,2,5,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(33,-3),.east⟩
def schedule := 0xd00000000000000100000100200000000100000100000100200000000100200000100000100200300000100000000100000100200300000100000000000100200000100200000000000000000000100200300000100200300000000100200000000100200300000000100000100000000100200000100200300000000000100000000000000100200300400000100000000000100000000000100000100000000000100000000000000100200300400000000000000000000100000000000100000100200000100000100000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 181, 183, 187, 189, 190, 192, 196, 198, 201, 202, 205, 207, 209, 210, 213, 215, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 181, 183, 187, 189, 190, 192, 196, 198, 201, 202, 205, 207, 209, 210, 213, 215, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 26434 (start 25) gridRef14x704 := runRef14x704

theorem grid : Lift.gate 220 36 25 frame split 150762
    (Carrier.stop 220 schedule gridRef14x704) = true := by decide +kernel

theorem entered : Lift.Entry rule 150762 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-27,58,57⟩ 219 25 150762
    (Carrier.stop 220 schedule gridRef14x704) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 150762 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 150762 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [12, 26, 40, 54, 68, 81, 82, 84, 86, 88, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120, 122, 123, 124, 126, 131, 132, 133, 134, 136, 137, 138, 142, 145, 146, 148, 150, 151, 155, 156, 159, 160, 164, 168, 169, 170, 171, 172, 173, 176, 179, 180, 181, 183, 187, 189, 190, 192, 196, 198, 201, 202, 205, 207, 209, 210, 213, 215, 216, 217, 218]

theorem transferred : RawEntry witness split 150762 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 150762 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 150762 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=150762) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (150762+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=150762) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 150762 frame ∧
      Highway (fun i => orbit v (150762+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x704
