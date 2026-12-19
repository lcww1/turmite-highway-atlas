import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x928 231 0x1000000000000100200000000000000000100200000000100200300400000100200300000100200300000100000000000000100000000000000000000100200000100000100000100200000100000000100200300400500600700800000100000000000000000000000100200000100000000100000000000100200300400000100000100200300000100200300000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 6938
#last_grid gridRef17x928 runRef17x928

namespace Ref17x928
def rule := Lift.literal 230 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 140, 144, 146, 151, 152, 153, 155, 156, 158, 161, 162, 163, 164, 165, 166, 167, 169, 178, 179, 181, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 199, 200, 201, 203, 207, 211, 216, 217, 220, 221, 222, 223, 224, 227, 228, 229]
def split : Second.Split 15 := ⟨8,11,15,4,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0x1000000000000100200000000000000000100200000000100200300400000100200300000100200300000100000000000000100000000000000000000100200000100000100000100200000100000000100200300400500600700800000100000000000000000000000100200000100000000100000000000100200300400000100000100200300000100200300000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 140, 144, 146, 151, 152, 153, 155, 156, 158, 161, 162, 163, 164, 165, 166, 167, 169, 178, 179, 181, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 199, 200, 201, 203, 207, 211, 216, 217, 220, 221, 222, 223, 224, 227, 228, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=230) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 140, 144, 146, 151, 152, 153, 155, 156, 158, 161, 162, 163, 164, 165, 166, 167, 169, 178, 179, 181, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 199, 200, 201, 203, 207, 211, 216, 217, 220, 221, 222, 223, 224, 227, 228, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 6938 (start 25) gridRef17x928 := runRef17x928

theorem grid : Lift.gate 231 19 25 frame split 64048
    (Carrier.stop 231 schedule gridRef17x928) = true := by decide +kernel

theorem entered : Lift.Entry rule 64048 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,41,32⟩ 230 25 64048
    (Carrier.stop 231 schedule gridRef17x928) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64048 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64048 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 140, 144, 146, 151, 152, 153, 155, 156, 158, 161, 162, 163, 164, 165, 166, 167, 169, 178, 179, 181, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 199, 200, 201, 203, 207, 211, 216, 217, 220, 221, 222, 223, 224, 227, 228, 229]

theorem transferred : RawEntry witness split 64048 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64048 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64048 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64048) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64048+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64048) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64048 frame ∧
      Highway (fun i => orbit v (64048+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x928
