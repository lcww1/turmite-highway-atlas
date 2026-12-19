import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x127 187 0xe00000000100200300000000000100000000100000000000000000000000000100200000000100000000100200000100000000000000000100000100200300000100200000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 3161
#last_grid gridRef15x127 runRef15x127

namespace Ref15x127
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 144, 148, 150, 151, 152, 153, 154, 156, 159, 160, 162, 163, 166, 167, 168, 169, 170, 171, 172, 173, 175, 176, 178, 179, 180, 184, 185]
def split : Second.Split 13 := ⟨0,9,1,10,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0xe00000000100200300000000000100000000100000000000000000000000000100200000000100000000100200000100000000000000000100000100200300000100200000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 144, 148, 150, 151, 152, 153, 154, 156, 159, 160, 162, 163, 166, 167, 168, 169, 170, 171, 172, 173, 175, 176, 178, 179, 180, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 144, 148, 150, 151, 152, 153, 154, 156, 159, 160, 162, 163, 166, 167, 168, 169, 170, 171, 172, 173, 175, 176, 178, 179, 180, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 3161 (start 11) gridRef15x127 := runRef15x127

theorem grid : Lift.gate 187 21 11 frame split 31696
    (Carrier.stop 187 schedule gridRef15x127) = true := by decide +kernel

theorem entered : Lift.Entry rule 31696 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,31,32⟩ 186 11 31696
    (Carrier.stop 187 schedule gridRef15x127) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31696 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31696 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 144, 148, 150, 151, 152, 153, 154, 156, 159, 160, 162, 163, 166, 167, 168, 169, 170, 171, 172, 173, 175, 176, 178, 179, 180, 184, 185]

theorem transferred : RawEntry witness split 31696 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31696 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31696 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31696) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31696+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=31696) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31696 frame ∧
      Highway (fun i => orbit v (31696+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x127
