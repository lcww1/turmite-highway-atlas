import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x575 212 0xe00f00000100000100000000100200000100000000000100200300400500000100000100200000000100000100200300000000100200000100200000000100200300400500600000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 4042
#last_grid gridRef15x575 runRef15x575

namespace Ref15x575
def rule := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 171, 172, 175, 178, 179, 183, 185, 186, 189, 191, 197, 198, 199, 201, 204, 205, 207, 209]
def split : Second.Split 13 := ⟨3,5,1,7,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xe00f00000100000100000000100200000100000000000100200300400500000100000100200000000100000100200300000000100200000100200000000100200300400500600000100000100200000100200300400500600000100200000100000000000100200300400500600000100200000000000000100000100200000000100200000100200300400500000100000100200300000000100200300000100200300400000000000100000100200300400500000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 171, 172, 175, 178, 179, 183, 185, 186, 189, 191, 197, 198, 199, 201, 204, 205, 207, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=211) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 171, 172, 175, 178, 179, 183, 185, 186, 189, 191, 197, 198, 199, 201, 204, 205, 207, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 4042 (start 16) gridRef15x575 := runRef15x575

theorem grid : Lift.gate 212 19 16 frame split 45954
    (Carrier.stop 212 schedule gridRef15x575) = true := by decide +kernel

theorem entered : Lift.Entry rule 45954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,40,35⟩ 211 16 45954
    (Carrier.stop 212 schedule gridRef15x575) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45954 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 97, 99, 100, 101, 106, 110, 111, 115, 117, 123, 126, 127, 130, 132, 133, 134, 135, 138, 145, 146, 147, 149, 152, 159, 162, 164, 171, 172, 175, 178, 179, 183, 185, 186, 189, 191, 197, 198, 199, 201, 204, 205, 207, 209]

theorem transferred : RawEntry witness split 45954 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45954 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45954+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=45954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45954 frame ∧
      Highway (fun i => orbit v (45954+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x575
