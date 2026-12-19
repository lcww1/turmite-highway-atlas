import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1329 247 0x1001101201301400000100000100200000000100200000100000000000000100000100000100200000100200300000000100000000000100200000100200000100200300400500000100200000100000000000000100000000000000100000100000100200000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 5820
#last_grid gridRef17x1329 runRef17x1329

namespace Ref17x1329
def rule := Lift.literal 246 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 184, 186, 187, 188, 189, 191, 192, 193, 194, 196, 199, 205, 208, 211, 212, 213, 215, 216, 220, 223, 225, 227, 228, 229, 230, 232, 235, 236, 239, 241]
def split : Second.Split 15 := ⟨7,0,14,5,13,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0x1001101201301400000100000100200000000100200000100000000000000100000100000100200000100200300000000100000000000100200000100200000100200300400500000100200000100000000000000100000000000000100000100000100200000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 184, 186, 187, 188, 189, 191, 192, 193, 194, 196, 199, 205, 208, 211, 212, 213, 215, 216, 220, 223, 225, 227, 228, 229, 230, 232, 235, 236, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=246) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 184, 186, 187, 188, 189, 191, 192, 193, 194, 196, 199, 205, 208, 211, 212, 213, 215, 216, 220, 223, 225, 227, 228, 229, 230, 232, 235, 236, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 5820 (start 25) gridRef17x1329 := runRef17x1329

theorem grid : Lift.gate 247 14 25 frame split 62645
    (Carrier.stop 247 schedule gridRef17x1329) = true := by decide +kernel

theorem entered : Lift.Entry rule 62645 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,32,41⟩ 246 25 62645
    (Carrier.stop 247 schedule gridRef17x1329) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62645 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62645 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 182, 184, 186, 187, 188, 189, 191, 192, 193, 194, 196, 199, 205, 208, 211, 212, 213, 215, 216, 220, 223, 225, 227, 228, 229, 230, 232, 235, 236, 239, 241]

theorem transferred : RawEntry witness split 62645 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62645 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62645 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=62645) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62645+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=62645) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62645 frame ∧
      Highway (fun i => orbit v (62645+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1329
