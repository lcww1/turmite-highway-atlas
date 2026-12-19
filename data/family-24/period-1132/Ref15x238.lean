import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x238 181 0xe00f01000000000100200000100200300400500600000100200300000000100200300000000000000100000100200000100200000000100200000000100000100200000100200000000100200000100200300000100000000100000000000100000000000100000100000000100000000100200300000100200300400500000100000000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2843
#last_grid gridRef15x238 runRef15x238

namespace Ref15x238
def rule := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 89, 91, 93, 94, 96, 102, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 122, 123, 125, 129, 132, 133, 136, 139, 141, 142, 145, 146, 149, 152, 154, 155, 156, 157, 161, 162, 166, 173, 176, 177]
def split : Second.Split 13 := ⟨9,6,13,1,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f01000000000100200000100200300400500600000100200300000000100200300000000000000100000100200000100200000000100200000000100000100200000100200000000100200000100200300000100000000100000000000100000000000100000100000000100000000100200300000100200300400500000100000000100000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 93, 94, 96, 102, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 122, 123, 125, 129, 132, 133, 136, 139, 141, 142, 145, 146, 149, 152, 154, 155, 156, 157, 161, 162, 166, 173, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=180) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 93, 94, 96, 102, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 122, 123, 125, 129, 132, 133, 136, 139, 141, 142, 145, 146, 149, 152, 154, 155, 156, 157, 161, 162, 166, 173, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 2843 (start 11) gridRef15x238 := runRef15x238

theorem grid : Lift.gate 181 16 11 frame split 31975
    (Carrier.stop 181 schedule gridRef15x238) = true := by decide +kernel

theorem entered : Lift.Entry rule 31975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,28,36⟩ 180 11 31975
    (Carrier.stop 181 schedule gridRef15x238) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31975 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 89, 91, 93, 94, 96, 102, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 122, 123, 125, 129, 132, 133, 136, 139, 141, 142, 145, 146, 149, 152, 154, 155, 156, 157, 161, 162, 166, 173, 176, 177]

theorem transferred : RawEntry witness split 31975 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31975 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31975+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31975 frame ∧
      Highway (fun i => orbit v (31975+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x238
