import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x561 244 0xe00000000000000000000000000000100200000000000100200000000100200300400000000100000100200300000000000000100200300000000100200300000100200000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 7095
#last_grid gridRef15x561 runRef15x561

namespace Ref15x561
def rule := Lift.literal 243 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 201, 205, 206, 210, 211, 212, 213, 217, 219, 220, 225, 226, 229, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241, 242]
def split : Second.Split 13 := ⟨7,7,12,3,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xe00000000000000000000000000000100200000000000100200000000100200300400000000100000100200300000000000000100200300000000100200300000100200000000100200300000100000100000100200300000100200000000100000000000000100000100200300400000100200300400000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 201, 205, 206, 210, 211, 212, 213, 217, 219, 220, 225, 226, 229, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=243) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 201, 205, 206, 210, 211, 212, 213, 217, 219, 220, 225, 226, 229, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 7095 (start 19) gridRef15x561 := runRef15x561

theorem grid : Lift.gate 244 21 19 frame split 61640
    (Carrier.stop 244 schedule gridRef15x561) = true := by decide +kernel

theorem entered : Lift.Entry rule 61640 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,39,35⟩ 243 19 61640
    (Carrier.stop 244 schedule gridRef15x561) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61640 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61640 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 169, 174, 176, 177, 178, 179, 181, 182, 185, 189, 191, 193, 197, 198, 201, 205, 206, 210, 211, 212, 213, 217, 219, 220, 225, 226, 229, 230, 231, 234, 235, 236, 237, 238, 239, 240, 241, 242]

theorem transferred : RawEntry witness split 61640 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61640 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61640 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61640) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61640+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61640) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61640 frame ∧
      Highway (fun i => orbit v (61640+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x561
