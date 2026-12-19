import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x180 220 0xe00000100200000000000000100000100000000100200000000000000000000000100200000000000100000100200300000000000000100200300400000000100200000000000000100000100200300000100000100200300400000100000100200000100000100000100200300400500600700000000100200000100200300400000000100000000100200000000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 6419
#last_grid gridRef15x180 runRef15x180

namespace Ref15x180
def rule := Lift.literal 219 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 129, 130, 132, 133, 138, 141, 142, 150, 152, 154, 157, 159, 164, 166, 170, 172, 173, 174, 175, 178, 179, 184, 185, 186, 187, 191, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 207, 208, 210, 212, 213, 214, 215, 218]
def split : Second.Split 13 := ⟨9,11,1,1,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00000100200000000000000100000100000000100200000000000000000000000100200000000000100000100200300000000000000100200300400000000100200000000000000100000100200300000100000100200300400000100000100200000100000100000100200300400500600700000000100200000100200300400000000100000000100200000000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 129, 130, 132, 133, 138, 141, 142, 150, 152, 154, 157, 159, 164, 166, 170, 172, 173, 174, 175, 178, 179, 184, 185, 186, 187, 191, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 207, 208, 210, 212, 213, 214, 215, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=219) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 129, 130, 132, 133, 138, 141, 142, 150, 152, 154, 157, 159, 164, 166, 170, 172, 173, 174, 175, 178, 179, 184, 185, 186, 187, 191, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 207, 208, 210, 212, 213, 214, 215, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 6419 (start 21) gridRef15x180 := runRef15x180

theorem grid : Lift.gate 220 13 21 frame split 53271
    (Carrier.stop 220 schedule gridRef15x180) = true := by decide +kernel

theorem entered : Lift.Entry rule 53271 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,37,35⟩ 219 21 53271
    (Carrier.stop 220 schedule gridRef15x180) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53271 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53271 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 126, 129, 130, 132, 133, 138, 141, 142, 150, 152, 154, 157, 159, 164, 166, 170, 172, 173, 174, 175, 178, 179, 184, 185, 186, 187, 191, 193, 194, 195, 198, 199, 200, 201, 202, 203, 204, 207, 208, 210, 212, 213, 214, 215, 218]

theorem transferred : RawEntry witness split 53271 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53271 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53271 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53271) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53271+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=53271) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53271 frame ∧
      Highway (fun i => orbit v (53271+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x180
