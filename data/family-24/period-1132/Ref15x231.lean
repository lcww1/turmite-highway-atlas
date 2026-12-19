import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x231 225 0xe00000100200000000100200300400500000100200000000100000100200300000100000000000000000000000100200300000000000000100000100200300400000100000000000100000000000000100200300400000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 8466
#last_grid gridRef15x231 runRef15x231

namespace Ref15x231
def rule := Lift.literal 224 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 172, 173, 174, 175, 177, 178, 179, 181, 186, 188, 189, 190, 191, 195, 196, 197, 198, 199, 200, 201, 203, 207, 209, 210, 213, 219, 220, 223]
def split : Second.Split 13 := ⟨9,7,6,1,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000100200000000100200300400500000100200000000100000100200300000100000000000000000000000100200300000000000000100000100200300400000100000000000100000000000000100200300400000100200300400000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 172, 173, 174, 175, 177, 178, 179, 181, 186, 188, 189, 190, 191, 195, 196, 197, 198, 199, 200, 201, 203, 207, 209, 210, 213, 219, 220, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=224) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 172, 173, 174, 175, 177, 178, 179, 181, 186, 188, 189, 190, 191, 195, 196, 197, 198, 199, 200, 201, 203, 207, 209, 210, 213, 219, 220, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 8466 (start 20) gridRef15x231 := runRef15x231

theorem grid : Lift.gate 225 14 20 frame split 58429
    (Carrier.stop 225 schedule gridRef15x231) = true := by decide +kernel

theorem entered : Lift.Entry rule 58429 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,37,36⟩ 224 20 58429
    (Carrier.stop 225 schedule gridRef15x231) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58429 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58429 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 167, 172, 173, 174, 175, 177, 178, 179, 181, 186, 188, 189, 190, 191, 195, 196, 197, 198, 199, 200, 201, 203, 207, 209, 210, 213, 219, 220, 223]

theorem transferred : RawEntry witness split 58429 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58429 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58429 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58429) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58429+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58429) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58429 frame ∧
      Highway (fun i => orbit v (58429+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x231
