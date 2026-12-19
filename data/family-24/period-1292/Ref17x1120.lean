import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1120 212 0x1000000100200000100200000100000100200300400000000000100000000100200300400500000100200300400500600000100000100200300400500600700800900000000000000100200300000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 7291
#last_grid gridRef17x1120 runRef17x1120

namespace Ref17x1120
def rule := Lift.literal 211 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 164, 165, 166, 167, 177, 179, 186, 192, 193, 195, 196, 197, 202, 204, 207, 210]
def split : Second.Split 15 := ⟨7,13,15,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100200000100200000100000100200300400000000000100000000100200300400500000100200300400500600000100000100200300400500600700800900000000000000100200300000000000100200000000000000100000000000100200000000100200000100000000100200300000100200000100200300400500000100200300400500600000100000000000100200000100200000000000000100200000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 164, 165, 166, 167, 177, 179, 186, 192, 193, 195, 196, 197, 202, 204, 207, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=211) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 164, 165, 166, 167, 177, 179, 186, 192, 193, 195, 196, 197, 202, 204, 207, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 7291 (start 24) gridRef17x1120 := runRef17x1120

theorem grid : Lift.gate 212 13 24 frame split 84291
    (Carrier.stop 212 schedule gridRef17x1120) = true := by decide +kernel

theorem entered : Lift.Entry rule 84291 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,57,36⟩ 211 24 84291
    (Carrier.stop 212 schedule gridRef17x1120) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84291 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84291 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [15, 32, 49, 66, 83, 99, 100, 102, 105, 106, 107, 108, 111, 114, 115, 116, 118, 125, 131, 134, 138, 139, 141, 144, 145, 148, 149, 150, 152, 153, 154, 155, 158, 159, 160, 164, 165, 166, 167, 177, 179, 186, 192, 193, 195, 196, 197, 202, 204, 207, 210]

theorem transferred : RawEntry witness split 84291 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84291 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84291 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84291) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84291+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84291) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84291 frame ∧
      Highway (fun i => orbit v (84291+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1120
