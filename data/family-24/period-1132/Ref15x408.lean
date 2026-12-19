import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x408 228 0xe00000100000000000100000100000000100000100200300000100000000000100200300000000000100200300400000000100000100000000000000000100200000100000100000100000100000100200000000100000100200000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 10449
#last_grid gridRef15x408 runRef15x408

namespace Ref15x408
def rule := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 215, 217, 218, 220, 222, 223, 224, 226]
def split : Second.Split 13 := ⟨2,5,2,8,6,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xe00000100000000000100000100000000100000100200300000100000000000100200300000000000100200300400000000100000100000000000000000100200000100000100000100000100000100200000000100000100200000100000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 215, 217, 218, 220, 222, 223, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 215, 217, 218, 220, 222, 223, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 10449 (start 19) gridRef15x408 := runRef15x408

theorem grid : Lift.gate 228 15 19 frame split 74203
    (Carrier.stop 228 schedule gridRef15x408) = true := by decide +kernel

theorem entered : Lift.Entry rule 74203 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,33,41⟩ 227 19 74203
    (Carrier.stop 228 schedule gridRef15x408) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74203 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74203 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 167, 170, 172, 173, 176, 178, 180, 182, 184, 187, 188, 189, 190, 191, 193, 195, 196, 201, 202, 203, 207, 208, 209, 211, 215, 217, 218, 220, 222, 223, 224, 226]

theorem transferred : RawEntry witness split 74203 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74203 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74203 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74203) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74203+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74203) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74203 frame ∧
      Highway (fun i => orbit v (74203+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x408
