import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x207 242 0xe00000000000000100000100200000100200000000000000000100000100200000100000100000000100200300400000000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 14053
#last_grid gridRef15x207 runRef15x207

namespace Ref15x207
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 215, 216, 218, 220, 223, 225, 226, 227, 228, 229, 232, 235, 237, 238, 239, 240]
def split : Second.Split 13 := ⟨9,9,2,1,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0xe00000000000000100000100200000100200000000000000000100000100200000100000100000000100200300400000000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 215, 216, 218, 220, 223, 225, 226, 227, 228, 229, 232, 235, 237, 238, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 215, 216, 218, 220, 223, 225, 226, 227, 228, 229, 232, 235, 237, 238, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14053 (start 23) gridRef15x207 := runRef15x207

theorem grid : Lift.gate 242 21 23 frame split 100470
    (Carrier.stop 242 schedule gridRef15x207) = true := by decide +kernel

theorem entered : Lift.Entry rule 100470 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,45,47⟩ 241 23 100470
    (Carrier.stop 242 schedule gridRef15x207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100470 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100470 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 210, 215, 216, 218, 220, 223, 225, 226, 227, 228, 229, 232, 235, 237, 238, 239, 240]

theorem transferred : RawEntry witness split 100470 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100470 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100470 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100470) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100470+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=100470) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100470 frame ∧
      Highway (fun i => orbit v (100470+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x207
