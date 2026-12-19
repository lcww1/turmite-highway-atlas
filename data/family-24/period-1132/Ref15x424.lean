import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x424 191 0xe00f01001100000000100000000100200000100200000100000000000000000100000000100000000000000100000100000000000100200300000100200300400000000100200000000100200000100000000100200000100200000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 6383
#last_grid gridRef15x424 runRef15x424

namespace Ref15x424
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 133, 136, 137, 139, 142, 143, 146, 147, 152, 156, 157, 158, 160, 162, 163, 164, 165, 167, 168, 170, 171, 172, 173, 174, 176, 179, 182, 183, 185, 186]
def split : Second.Split 13 := ⟨2,6,4,8,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xe00f01001100000000100000000100200000100200000100000000000000000100000000100000000000000100000100000000000100200300000100200300400000000100200000000100200000100000000100200000100200000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 133, 136, 137, 139, 142, 143, 146, 147, 152, 156, 157, 158, 160, 162, 163, 164, 165, 167, 168, 170, 171, 172, 173, 174, 176, 179, 182, 183, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 133, 136, 137, 139, 142, 143, 146, 147, 152, 156, 157, 158, 160, 162, 163, 164, 165, 167, 168, 170, 171, 172, 173, 174, 176, 179, 182, 183, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 6383 (start 22) gridRef15x424 := runRef15x424

theorem grid : Lift.gate 191 13 22 frame split 49307
    (Carrier.stop 191 schedule gridRef15x424) = true := by decide +kernel

theorem entered : Lift.Entry rule 49307 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,42,34⟩ 190 22 49307
    (Carrier.stop 191 schedule gridRef15x424) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49307 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49307 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 133, 136, 137, 139, 142, 143, 146, 147, 152, 156, 157, 158, 160, 162, 163, 164, 165, 167, 168, 170, 171, 172, 173, 174, 176, 179, 182, 183, 185, 186]

theorem transferred : RawEntry witness split 49307 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49307 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49307 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49307) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49307+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=49307) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49307 frame ∧
      Highway (fun i => orbit v (49307+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x424
