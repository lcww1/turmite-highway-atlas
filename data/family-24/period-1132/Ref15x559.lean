import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x559 230 0xe00000100200300400000100000100000100000000100000000100000100200300400000000000000000000000100000100000000100000000100200300000000000000000000100000000000000000100000100000100200300400500600000000000000000000000000100200000100000000000000000100200300400500000000000100000000000100000000000100200000000100000000100000100000100000000100000000100000100000100000100200300000100000000100200300400500600000000000000100000100000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 19839
#last_grid gridRef15x559 runRef15x559

namespace Ref15x559
def rule := Lift.literal 229 [13, 28, 43, 58, 73, 87, 89, 90, 92, 94, 95, 96, 97, 104, 105, 107, 111, 113, 115, 117, 118, 120, 121, 123, 125, 127, 128, 130, 131, 134, 135, 136, 138, 139, 140, 142, 143, 144, 150, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 165, 166, 173, 175, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 192, 193, 195, 196, 198, 200, 201, 202, 203, 204, 205, 206, 211, 213, 214, 216, 217, 219, 221, 223, 228]
def split : Second.Split 13 := ⟨3,3,13,7,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,27),.west⟩
def schedule := 0xe00000100200300400000100000100000100000000100000000100000100200300400000000000000000000000100000100000000100000000100200300000000000000000000100000000000000000100000100000100200300400500600000000000000000000000000100200000100000000000000000100200300400500000000000100000000000100000000000100200000000100000000100000100000100000000100000000100000100000100000100200300000100000000100200300400500600000000000000100000100000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 92, 94, 95, 96, 97, 104, 105, 107, 111, 113, 115, 117, 118, 120, 121, 123, 125, 127, 128, 130, 131, 134, 135, 136, 138, 139, 140, 142, 143, 144, 150, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 165, 166, 173, 175, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 192, 193, 195, 196, 198, 200, 201, 202, 203, 204, 205, 206, 211, 213, 214, 216, 217, 219, 221, 223, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 89, 90, 92, 94, 95, 96, 97, 104, 105, 107, 111, 113, 115, 117, 118, 120, 121, 123, 125, 127, 128, 130, 131, 134, 135, 136, 138, 139, 140, 142, 143, 144, 150, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 165, 166, 173, 175, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 192, 193, 195, 196, 198, 200, 201, 202, 203, 204, 205, 206, 211, 213, 214, 216, 217, 219, 221, 223, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 19839 (start 23) gridRef15x559 := runRef15x559

theorem grid : Lift.gate 230 19 23 frame split 121402
    (Carrier.stop 230 schedule gridRef15x559) = true := by decide +kernel

theorem entered : Lift.Entry rule 121402 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,39,57⟩ 229 23 121402
    (Carrier.stop 230 schedule gridRef15x559) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121402 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121402 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [13, 28, 43, 58, 73, 87, 89, 90, 92, 94, 95, 96, 97, 104, 105, 107, 111, 113, 115, 117, 118, 120, 121, 123, 125, 127, 128, 130, 131, 134, 135, 136, 138, 139, 140, 142, 143, 144, 150, 151, 152, 153, 154, 156, 159, 160, 161, 162, 163, 164, 165, 166, 173, 175, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 192, 193, 195, 196, 198, 200, 201, 202, 203, 204, 205, 206, 211, 213, 214, 216, 217, 219, 221, 223, 228]

theorem transferred : RawEntry witness split 121402 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121402 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121402 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=121402) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121402+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=121402) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121402 frame ∧
      Highway (fun i => orbit v (121402+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x559
