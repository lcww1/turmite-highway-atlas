import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x546 221 0xe00000000000000000100200000000000100200000100000000000000100000100200300000100000100000000000000100200000000100200000000000100200000000000100200300400500000000100000100000100200000000000000100000000100000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 10329
#last_grid gridRef15x546 runRef15x546

namespace Ref15x546
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 155, 156, 158, 159, 160, 161, 164, 166, 168, 169, 175, 176, 177, 180, 181, 182, 185, 186, 189, 190, 191, 192, 194, 196, 200, 202, 203, 204, 205, 207, 210, 211, 212, 215, 216, 217, 218, 219]
def split : Second.Split 13 := ⟨7,8,13,3,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000000000000000100200000000000100200000100000000000000100000100200300000100000100000000000000100200000000100200000000000100200000000000100200300400500000000100000100000100200000000000000100000000100000000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 155, 156, 158, 159, 160, 161, 164, 166, 168, 169, 175, 176, 177, 180, 181, 182, 185, 186, 189, 190, 191, 192, 194, 196, 200, 202, 203, 204, 205, 207, 210, 211, 212, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 155, 156, 158, 159, 160, 161, 164, 166, 168, 169, 175, 176, 177, 180, 181, 182, 185, 186, 189, 190, 191, 192, 194, 196, 200, 202, 203, 204, 205, 207, 210, 211, 212, 215, 216, 217, 218, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 10329 (start 17) gridRef15x546 := runRef15x546

theorem grid : Lift.gate 221 14 17 frame split 68835
    (Carrier.stop 221 schedule gridRef15x546) = true := by decide +kernel

theorem entered : Lift.Entry rule 68835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,37,36⟩ 220 17 68835
    (Carrier.stop 221 schedule gridRef15x546) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68835 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 153, 155, 156, 158, 159, 160, 161, 164, 166, 168, 169, 175, 176, 177, 180, 181, 182, 185, 186, 189, 190, 191, 192, 194, 196, 200, 202, 203, 204, 205, 207, 210, 211, 212, 215, 216, 217, 218, 219]

theorem transferred : RawEntry witness split 68835 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68835 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68835+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68835 frame ∧
      Highway (fun i => orbit v (68835+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x546
