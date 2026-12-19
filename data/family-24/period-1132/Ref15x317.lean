import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x317 223 0xe00f00000000000000000000100200000100000100200300400500000000100000100000000100000000000100000000000000100000000100200300000100200000100000000000100000100200000100000100200000100000000100000100200300000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 11370
#last_grid gridRef15x317 runRef15x317

namespace Ref15x317
def rule := Lift.literal 222 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 160, 162, 163, 165, 168, 170, 173, 175, 176, 177, 179, 182, 186, 187, 189, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 204, 210, 212, 215, 216, 217, 218, 219, 220]
def split : Second.Split 13 := ⟨1,10,9,9,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f00000000000000000000100200000100000100200300400500000000100000100000000100000000000100000000000000100000000100200300000100200000100000000000100000100200000100000100200000100000000100000100200300000000100000100000100200300000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 160, 162, 163, 165, 168, 170, 173, 175, 176, 177, 179, 182, 186, 187, 189, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 204, 210, 212, 215, 216, 217, 218, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=222) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 160, 162, 163, 165, 168, 170, 173, 175, 176, 177, 179, 182, 186, 187, 189, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 204, 210, 212, 215, 216, 217, 218, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 11370 (start 18) gridRef15x317 := runRef15x317

theorem grid : Lift.gate 223 22 18 frame split 87445
    (Carrier.stop 223 schedule gridRef15x317) = true := by decide +kernel

theorem entered : Lift.Entry rule 87445 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-26,39,49⟩ 222 18 87445
    (Carrier.stop 223 schedule gridRef15x317) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87445 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87445 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 151, 153, 155, 156, 160, 162, 163, 165, 168, 170, 173, 175, 176, 177, 179, 182, 186, 187, 189, 190, 191, 192, 194, 195, 196, 198, 199, 201, 203, 204, 210, 212, 215, 216, 217, 218, 219, 220]

theorem transferred : RawEntry witness split 87445 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87445 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87445 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87445) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87445+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=87445) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87445 frame ∧
      Highway (fun i => orbit v (87445+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x317
