import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x429 239 0xe00000000000000100000100000100000000100000100000100000000100000100200000000100000100200000000000100200000000000000100200300400000000100200000000000100200000100200300400000100000100000100200300000100200300400500600700000100200300400000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 27 "" 16384 20758
#last_grid gridRef15x429 runRef15x429

namespace Ref15x429
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 180, 182, 187, 190, 191, 192, 195, 196, 201, 202, 203, 204, 207, 208, 209, 212, 214, 215, 218, 220, 221, 223, 225, 227, 228, 230, 232, 234, 235, 236, 237]
def split : Second.Split 13 := ⟨2,6,9,8,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000000000000100000100000100000000100000100000100000000100000100200000000100000100200000000000100200000000000000100200300400000000100200000000000100200000100200300400000100000100000100200300000100200300400500600700000100200300400000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 180, 182, 187, 190, 191, 192, 195, 196, 201, 202, 203, 204, 207, 208, 209, 212, 214, 215, 218, 220, 221, 223, 225, 227, 228, 230, 232, 234, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 180, 182, 187, 190, 191, 192, 195, 196, 201, 202, 203, 204, 207, 208, 209, 212, 214, 215, 218, 220, 221, 223, 225, 227, 228, 230, 232, 234, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 20758 (start 27) gridRef15x429 := runRef15x429

theorem grid : Lift.gate 239 14 27 frame split 137945
    (Carrier.stop 239 schedule gridRef15x429) = true := by decide +kernel

theorem entered : Lift.Entry rule 137945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-20,55,52⟩ 238 27 137945
    (Carrier.stop 239 schedule gridRef15x429) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 137945 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 137945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 180, 182, 187, 190, 191, 192, 195, 196, 201, 202, 203, 204, 207, 208, 209, 212, 214, 215, 218, 220, 221, 223, 225, 227, 228, 230, 232, 234, 235, 236, 237]

theorem transferred : RawEntry witness split 137945 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 137945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 137945 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=137945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (137945+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=137945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 137945 frame ∧
      Highway (fun i => orbit v (137945+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x429
