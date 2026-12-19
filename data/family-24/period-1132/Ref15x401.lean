import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x401 235 0xe00f01001100000000000100200000100200000000100200000000100000000000000000000100000100200000000000000000100000000000000100000100200000000000000100200000100000000100000100000100200300000000100000000100000000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 18349
#last_grid gridRef15x401 runRef15x401

namespace Ref15x401
def rule := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 229, 230]
def split : Second.Split 13 := ⟨8,7,4,2,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01001100000000000100200000100200000000100200000000100000000000000000000100000100200000000000000000100000000000000100000100200000000000000100200000100000000100000100000100200300000000100000000100000000000000000100000000100000000000000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 229, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=234) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 229, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 18349 (start 19) gridRef15x401 := runRef15x401

theorem grid : Lift.gate 235 15 19 frame split 112063
    (Carrier.stop 235 schedule gridRef15x401) = true := by decide +kernel

theorem entered : Lift.Entry rule 112063 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,51,45⟩ 234 19 112063
    (Carrier.stop 235 schedule gridRef15x401) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112063 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112063 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 157, 158, 159, 161, 162, 164, 165, 166, 167, 168, 170, 171, 173, 174, 178, 180, 182, 183, 185, 188, 189, 190, 191, 194, 196, 197, 198, 199, 201, 202, 203, 204, 205, 208, 210, 211, 212, 213, 214, 215, 217, 218, 221, 222, 225, 228, 229, 230]

theorem transferred : RawEntry witness split 112063 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112063 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112063 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112063) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112063+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=112063) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112063 frame ∧
      Highway (fun i => orbit v (112063+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x401
