import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x223 241 0xe00000100200000100200300400500000100000100200300400000000100000000000000100000100200000000100200000100000000000000100000000000000100200000000000100200300400000100000000000000100200000000000100200000100000000100000100000100200000100200300000100000100200000000100200300400500600700800000100200300000000100200300400500600700000000000100000100200000000100200300400500000000000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 21067
#last_grid gridRef15x223 runRef15x223

namespace Ref15x223
def rule := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 96, 98, 99, 101, 102, 106, 107, 108, 109, 110, 114, 116, 117, 118, 119, 125, 126, 129, 131, 132, 133, 141, 142, 146, 155, 156, 159, 161, 165, 168, 170, 172, 173, 175, 178, 179, 180, 183, 184, 185, 186, 188, 193, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 208, 211, 212, 215, 217, 218, 219, 220, 222, 223, 228, 230, 236, 239]
def split : Second.Split 13 := ⟨1,3,13,9,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-27),.south⟩
def schedule := 0xe00000100200000100200300400500000100000100200300400000000100000000000000100000100200000000100200000100000000000000100000000000000100200000000000100200300400000100000000000000100200000000000100200000100000000100000100000100200000100200300000100000100200000000100200300400500600700800000100200300000000100200300400500600700000000000100000100200000000100200300400500000000000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 96, 98, 99, 101, 102, 106, 107, 108, 109, 110, 114, 116, 117, 118, 119, 125, 126, 129, 131, 132, 133, 141, 142, 146, 155, 156, 159, 161, 165, 168, 170, 172, 173, 175, 178, 179, 180, 183, 184, 185, 186, 188, 193, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 208, 211, 212, 215, 217, 218, 219, 220, 222, 223, 228, 230, 236, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 96, 98, 99, 101, 102, 106, 107, 108, 109, 110, 114, 116, 117, 118, 119, 125, 126, 129, 131, 132, 133, 141, 142, 146, 155, 156, 159, 161, 165, 168, 170, 172, 173, 175, 178, 179, 180, 183, 184, 185, 186, 188, 193, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 208, 211, 212, 215, 217, 218, 219, 220, 222, 223, 228, 230, 236, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 21067 (start 24) gridRef15x223 := runRef15x223

theorem grid : Lift.gate 241 13 24 frame split 143975
    (Carrier.stop 241 schedule gridRef15x223) = true := by decide +kernel

theorem entered : Lift.Entry rule 143975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-28,53,52⟩ 240 24 143975
    (Carrier.stop 241 schedule gridRef15x223) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 143975 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 143975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [13, 28, 43, 58, 73, 87, 88, 90, 91, 94, 95, 96, 98, 99, 101, 102, 106, 107, 108, 109, 110, 114, 116, 117, 118, 119, 125, 126, 129, 131, 132, 133, 141, 142, 146, 155, 156, 159, 161, 165, 168, 170, 172, 173, 175, 178, 179, 180, 183, 184, 185, 186, 188, 193, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 208, 211, 212, 215, 217, 218, 219, 220, 222, 223, 228, 230, 236, 239]

theorem transferred : RawEntry witness split 143975 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 143975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 143975 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=143975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (143975+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=143975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 143975 frame ∧
      Highway (fun i => orbit v (143975+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x223
