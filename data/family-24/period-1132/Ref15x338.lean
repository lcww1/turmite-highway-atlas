import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x338 197 0xe00000100200300400000000100200300400000000000000100200300000000100000000000100200000000100200300400500600000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 6787
#last_grid gridRef15x338 runRef15x338

namespace Ref15x338
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 176, 177, 181, 182, 183, 184, 189, 190, 195]
def split : Second.Split 13 := ⟨2,0,2,8,11,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100200300400000000100200300400000000000000100200300000000100000000000100200000000100200300400500600000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 176, 177, 181, 182, 183, 184, 189, 190, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 176, 177, 181, 182, 183, 184, 189, 190, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 6787 (start 17) gridRef15x338 := runRef15x338

theorem grid : Lift.gate 197 17 17 frame split 61311
    (Carrier.stop 197 schedule gridRef15x338) = true := by decide +kernel

theorem entered : Lift.Entry rule 61311 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,37,40⟩ 196 17 61311
    (Carrier.stop 197 schedule gridRef15x338) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61311 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61311 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 176, 177, 181, 182, 183, 184, 189, 190, 195]

theorem transferred : RawEntry witness split 61311 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61311 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61311 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61311) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61311+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61311) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61311 frame ∧
      Highway (fun i => orbit v (61311+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x338
