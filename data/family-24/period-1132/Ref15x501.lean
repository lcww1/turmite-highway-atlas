import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x501 216 0xe00000100000100000000100200000000000100000000000000000100000000100000000100000000000100000000000000000100000000100200000000100000000100200300000000100200300400500000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 13317
#last_grid gridRef15x501 runRef15x501

namespace Ref15x501
def rule := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 167, 168, 172, 173, 175, 176, 179, 180, 182, 183, 184, 185, 186, 188, 189, 190, 192, 193, 195, 196, 198, 199, 200, 201, 202, 204, 205, 206, 209, 210, 212, 214]
def split : Second.Split 13 := ⟨8,0,2,2,11,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100000100000000100200000000000100000000000000000100000000100000000100000000000100000000000000000100000000100200000000100000000100200300000000100200300400500000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 167, 168, 172, 173, 175, 176, 179, 180, 182, 183, 184, 185, 186, 188, 189, 190, 192, 193, 195, 196, 198, 199, 200, 201, 202, 204, 205, 206, 209, 210, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 167, 168, 172, 173, 175, 176, 179, 180, 182, 183, 184, 185, 186, 188, 189, 190, 192, 193, 195, 196, 198, 199, 200, 201, 202, 204, 205, 206, 209, 210, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 13317 (start 26) gridRef15x501 := runRef15x501

theorem grid : Lift.gate 216 21 26 frame split 109347
    (Carrier.stop 216 schedule gridRef15x501) = true := by decide +kernel

theorem entered : Lift.Entry rule 109347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,51,54⟩ 215 26 109347
    (Carrier.stop 216 schedule gridRef15x501) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109347 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 167, 168, 172, 173, 175, 176, 179, 180, 182, 183, 184, 185, 186, 188, 189, 190, 192, 193, 195, 196, 198, 199, 200, 201, 202, 204, 205, 206, 209, 210, 212, 214]

theorem transferred : RawEntry witness split 109347 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109347 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=109347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109347+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=109347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109347 frame ∧
      Highway (fun i => orbit v (109347+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x501
