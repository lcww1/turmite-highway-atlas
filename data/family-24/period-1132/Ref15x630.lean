import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x630 218 0xe00f00000000000000100000000000000000000100200000100000000100200000100000100000000000000100200300000100200300400000000100000000100200000000000100200000100000000100200000000100000100200300000100200300400500600000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 42 "" 16384 12416
#last_grid gridRef15x630 runRef15x630

namespace Ref15x630
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 94, 95, 96, 97, 99, 102, 104, 105, 106, 108, 112, 113, 115, 116, 117, 129, 142, 143, 145, 146, 148, 155, 159, 161, 162, 165, 166, 168, 171, 172, 173, 176, 177, 179, 180, 185, 189, 190, 191, 192, 194, 196, 199, 200, 202, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215]
def split : Second.Split 13 := ⟨3,9,0,7,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-35,-4),.south⟩
def schedule := 0xe00f00000000000000100000000000000000000100200000100000000100200000100000100000000000000100200300000100200300400000000100000000100200000000000100200000100000000100200000000100000100200300000100200300400500600000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000000100200300000100000000000100000100200000100000000000000000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 94, 95, 96, 97, 99, 102, 104, 105, 106, 108, 112, 113, 115, 116, 117, 129, 142, 143, 145, 146, 148, 155, 159, 161, 162, 165, 166, 168, 171, 172, 173, 176, 177, 179, 180, 185, 189, 190, 191, 192, 194, 196, 199, 200, 202, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 94, 95, 96, 97, 99, 102, 104, 105, 106, 108, 112, 113, 115, 116, 117, 129, 142, 143, 145, 146, 148, 155, 159, 161, 162, 165, 166, 168, 171, 172, 173, 176, 177, 179, 180, 185, 189, 190, 191, 192, 194, 196, 199, 200, 202, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 12416 (start 42) gridRef15x630 := runRef15x630

theorem grid : Lift.gate 218 35 42 frame split 118273
    (Carrier.stop 218 schedule gridRef15x630) = true := by decide +kernel

theorem entered : Lift.Entry rule 118273 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-38,-27,67,56⟩ 217 42 118273
    (Carrier.stop 218 schedule gridRef15x630) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118273 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118273 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 94, 95, 96, 97, 99, 102, 104, 105, 106, 108, 112, 113, 115, 116, 117, 129, 142, 143, 145, 146, 148, 155, 159, 161, 162, 165, 166, 168, 171, 172, 173, 176, 177, 179, 180, 185, 189, 190, 191, 192, 194, 196, 199, 200, 202, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215]

theorem transferred : RawEntry witness split 118273 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118273 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118273 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=118273) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118273+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=118273) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118273 frame ∧
      Highway (fun i => orbit v (118273+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x630
