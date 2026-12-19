import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1281 227 0x1000000100200300000100000000000100000000100200000000100000000100200300400000000000100000100000000100000000000000100000100000100200000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 14319
#last_grid gridRef17x1281 runRef17x1281

namespace Ref17x1281
def rule := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 186, 188, 190, 191, 192, 193, 195, 196, 198, 200, 201, 202, 207, 208, 210, 211, 214, 215, 217, 218, 219, 221, 225]
def split : Second.Split 15 := ⟨5,10,1,7,3,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x1000000100200300000100000000000100000000100200000000100000000100200300400000000000100000100000000100000000000000100000100000100200000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 186, 188, 190, 191, 192, 193, 195, 196, 198, 200, 201, 202, 207, 208, 210, 211, 214, 215, 217, 218, 219, 221, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 186, 188, 190, 191, 192, 193, 195, 196, 198, 200, 201, 202, 207, 208, 210, 211, 214, 215, 217, 218, 219, 221, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 14319 (start 19) gridRef17x1281 := runRef17x1281

theorem grid : Lift.gate 227 21 19 frame split 120039
    (Carrier.stop 227 schedule gridRef17x1281) = true := by decide +kernel

theorem entered : Lift.Entry rule 120039 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,50,46⟩ 226 19 120039
    (Carrier.stop 227 schedule gridRef17x1281) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 120039 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 120039 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 186, 188, 190, 191, 192, 193, 195, 196, 198, 200, 201, 202, 207, 208, 210, 211, 214, 215, 217, 218, 219, 221, 225]

theorem transferred : RawEntry witness split 120039 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 120039 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 120039 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120039) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (120039+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=120039) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 120039 frame ∧
      Highway (fun i => orbit v (120039+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1281
