import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x251 231 0xe00000100200000100200000100200300000000100200300400000000000000100000000000000000000000100200000000000100200000000100200000100200300000000000000100200000100200300400000000000100000000000000000100200300000000100200300000000000100200000000100200000100200300000100200000000100000100000000100200000100200300400500600000000000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 8744
#last_grid gridRef15x251 runRef15x251

namespace Ref15x251
def rule := Lift.literal 230 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 125, 126, 133, 136, 137, 139, 141, 142, 145, 149, 152, 153, 156, 157, 158, 162, 163, 167, 168, 169, 170, 171, 173, 174, 175, 180, 183, 184, 185, 186, 190, 193, 194, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 218, 219, 223, 226, 229]
def split : Second.Split 13 := ⟨9,6,0,1,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xe00000100200000100200000100200300000000100200300400000000000000100000000000000000000000100200000000000100200000000100200000100200300000000000000100200000100200300400000000000100000000000000000100200300000000100200300000000000100200000000100200000100200300000100200000000100000100000000100200000100200300400500600000000000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 231 schedule :=
  Lift.checked (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 125, 126, 133, 136, 137, 139, 141, 142, 145, 149, 152, 153, 156, 157, 158, 162, 163, 167, 168, 169, 170, 171, 173, 174, 175, 180, 183, 184, 185, 186, 190, 193, 194, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 218, 219, 223, 226, 229]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=230) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 125, 126, 133, 136, 137, 139, 141, 142, 145, 149, 152, 153, 156, 157, 158, 162, 163, 167, 168, 169, 170, 171, 173, 174, 175, 180, 183, 184, 185, 186, 190, 193, 194, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 218, 219, 223, 226, 229]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 231 schedule 8744 (start 17) gridRef15x251 := runRef15x251

theorem grid : Lift.gate 231 19 17 frame split 78705
    (Carrier.stop 231 schedule gridRef15x251) = true := by decide +kernel

theorem entered : Lift.Entry rule 78705 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,41,45⟩ 230 17 78705
    (Carrier.stop 231 schedule gridRef15x251) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78705 ≤ 230 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78705 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 124, 125, 126, 133, 136, 137, 139, 141, 142, 145, 149, 152, 153, 156, 157, 158, 162, 163, 167, 168, 169, 170, 171, 173, 174, 175, 180, 183, 184, 185, 186, 190, 193, 194, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 210, 211, 212, 213, 218, 219, 223, 226, 229]

theorem transferred : RawEntry witness split 78705 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78705 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78705 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=78705) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78705+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=78705) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 230 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78705 frame ∧
      Highway (fun i => orbit v (78705+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=230) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x251
