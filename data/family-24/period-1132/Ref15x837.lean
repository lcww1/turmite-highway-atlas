import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x837 219 0xe00f00000100200300000000100000100200300400000000100000100000100200300000100200000000000000000000100200000000100000100000000000100200000000000100200000000100200300400500600000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 8645
#last_grid gridRef15x837 runRef15x837

namespace Ref15x837
def rule := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 177, 178, 179, 181, 183, 184, 187, 188, 189, 190, 191, 192, 195, 199, 201, 203, 204, 209, 211, 212, 216]
def split : Second.Split 13 := ⟨6,0,2,4,11,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f00000100200300000000100000100200300400000000100000100000100200300000100200000000000000000000100200000000100000100000000000100200000000000100200000000100200300400500600000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 177, 178, 179, 181, 183, 184, 187, 188, 189, 190, 191, 192, 195, 199, 201, 203, 204, 209, 211, 212, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=218) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 177, 178, 179, 181, 183, 184, 187, 188, 189, 190, 191, 192, 195, 199, 201, 203, 204, 209, 211, 212, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 8645 (start 17) gridRef15x837 := runRef15x837

theorem grid : Lift.gate 219 25 17 frame split 72203
    (Carrier.stop 219 schedule gridRef15x837) = true := by decide +kernel

theorem entered : Lift.Entry rule 72203 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-24,38,48⟩ 218 17 72203
    (Carrier.stop 219 schedule gridRef15x837) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72203 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72203 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 168, 169, 172, 173, 174, 177, 178, 179, 181, 183, 184, 187, 188, 189, 190, 191, 192, 195, 199, 201, 203, 204, 209, 211, 212, 216]

theorem transferred : RawEntry witness split 72203 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72203 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72203 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72203) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72203+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72203) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72203 frame ∧
      Highway (fun i => orbit v (72203+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x837
