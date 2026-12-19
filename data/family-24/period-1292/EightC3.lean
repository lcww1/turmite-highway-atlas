import SevenC3
import NineteenC3
import SixC3
import NextC3
import Twin
import ExtendC3
import Four
import Case181x2
import Shared
import Shared15x265
import Order265
import Carry13x265
import Carry14x265

/-! One suffix shared by eight different reference lengths. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace EightC3
open Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def suffix := Lift.literal 350 [0, 1, 2, 5, 7, 11, 12, 13, 14, 18, 19, 20, 22, 23, 26, 27, 29, 30, 39, 40, 42, 46, 47, 48, 53, 54, 56, 58, 63, 64, 66, 67, 73, 81, 82, 87, 91, 92, 94, 95, 97, 101, 102, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 122, 124, 127, 129, 130, 136, 137, 138, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 157, 158, 160, 161, 162, 164, 171, 172, 175, 176, 178, 181, 182, 187, 188, 189, 191, 192, 195, 198, 200, 201, 203, 205, 210, 213, 219, 220, 221, 222, 225, 226, 234, 235, 236, 237, 238, 239, 242, 245, 246, 250, 251, 253, 254, 255, 257, 261, 262, 264, 265, 267, 269, 270, 273, 274, 276, 277, 278, 285, 287, 290, 291, 292, 294, 295, 297, 298, 300, 301, 303, 306, 307, 308, 309, 311, 313, 314, 316, 317, 318, 320, 321, 322, 323, 327, 329, 333, 335, 336, 338, 339, 343, 349]
def bound (n : Nat) := 6*n-3+351
def bit (n j : Nat) : Rotor :=
  if j < 6*n-3 then (if j%n=n-2 then .right else .left)
  else if j < bound n then letter suffix (j-(6*n-3)) else .right

def common (n k : Nat) : Word :=
  ⟨(List.range (bound n+k)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp [bound] at t⟩

theorem length (n k : Nat) : (common n k).turns.length = bound n+k := by simp [common]
theorem get {n k j : Nat} (h : j < bound n+k) :
    letter (common n k) j = bit n j := by
  rw [letter,length,Nat.mod_eq_of_lt h]
  simp [common,h]

def unbordered (n : Nat) : Bool :=
  (List.range (bound n-1)).all fun i =>
    (List.range 132).any fun j =>
      decide (j+(i+1) ≤ bound n ∧ bit n j ≠ bit n (j+(i+1)))

theorem prim {n : Nat} (k : Nat) (z : Primitive (common n 0))
    (h : unbordered n = true) (l : bit n 0 = .left) :
    Primitive (common n k) := by
  cases k with
  | zero => exact z
  | succ k =>
    intro q hq hlen per
    rw [length] at hlen
    by_cases b : q < bound n
    · simp only [unbordered,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at h
      obtain ⟨j,_,u,v⟩ := h (q-1) (by omega)
      rw [Nat.sub_add_cancel hq] at u v
      have e := per j
      rw [get (by omega),get (by omega)] at e
      exact v e
    · have e := per 0
      rw [Nat.zero_add,get (by omega),get (by omega),l] at e
      have a : ¬q < 6*n-3 := by unfold bound at b;omega
      simp [bit,b,a] at e

theorem preserves {w : Word} {n B : Nat} (hb : B ≤ bound n)
    (a : Agrees w (common n 0) B) (k : Nat) : Agrees w (common n k) B := by
  intro j hj
  rw [a j hj,get (by omega),get (by omega)]

theorem unchanged : Agrees SevenC3.suffix suffix 319 := CheckPrefix.sound (by decide +kernel)
#print axioms unchanged

theorem at12 (k : Nat) :
    Primitive (common 12 k) ∧
    RawEntry (common 12 k) Order265.split 22230 Order265.frame ∧
    AlignedWalk (common 12 k) Order265.split 22230 Order265.frame ∧
    Highway (fun j => orbit (common 12 k) (22230+j)) 892 (2,-2) := by
  have a : Agrees Order265.rule (common 12 0) 133 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Order265.origin Order265.prefix_agrees (by decide)
    (Balance.covered Order265.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at12

theorem at13 (k : Nat) :
    Primitive (common 13 k) ∧
    RawEntry (common 13 k) Carry13x265.split 115283 Carry13x265.frame ∧
    AlignedWalk (common 13 k) Carry13x265.split 115283 Carry13x265.frame ∧
    Highway (fun j => orbit (common 13 k) (115283+j)) 972 (2,2) := by
  have a : Agrees Carry13x265.rule (common 13 0) 227 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry13x265.origin Carry13x265.prefix_agrees (by decide)
    (Balance.covered Carry13x265.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at13

theorem at14 (k : Nat) :
    Primitive (common 14 k) ∧
    RawEntry (common 14 k) Carry14x265.split 46650 Carry14x265.frame ∧
    AlignedWalk (common 14 k) Carry14x265.split 46650 Carry14x265.frame ∧
    Highway (fun j => orbit (common 14 k) (46650+j)) 1052 (2,-2) := by
  have a : Agrees Carry14x265.rule (common 14 0) 181 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry14x265.origin Carry14x265.prefix_agrees (by decide)
    (Balance.covered Carry14x265.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at14

theorem at15 (k : Nat) :
    Primitive (common 15 k) ∧
    RawEntry (common 15 k) Shared15x265.split 231227 Shared15x265.frame ∧
    AlignedWalk (common 15 k) Shared15x265.split 231227 Shared15x265.frame ∧
    Highway (fun j => orbit (common 15 k) (231227+j)) 1132 (2,2) := by
  have a : Agrees Shared15x265.rule (common 15 0) 268 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Shared15x265.origin Shared15x265.prefix_agrees (by decide)
    (Balance.covered Shared15x265.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at15

theorem at16 (k : Nat) :
    Primitive (common 16 k) ∧
    RawEntry (common 16 k) Case181x2.split 284132 Case181x2.frame ∧
    AlignedWalk (common 16 k) Case181x2.split 284132 Case181x2.frame ∧
    Highway (fun j => orbit (common 16 k) (284132+j)) 1212 (-2,2) := by
  have a : Agrees Case181x2.rule (common 16 0) 299 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Case181x2.origin Case181x2.prefix_agrees (by decide)
    (Balance.covered Case181x2.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at16

theorem at17 (k : Nat) :
    Primitive (common 17 k) ∧
    RawEntry (common 17 k) ExtendC3.split 311977 ExtendC3.frame ∧
    AlignedWalk (common 17 k) ExtendC3.split 311977 ExtendC3.frame ∧
    Highway (fun j => orbit (common 17 k) (311977+j)) 1292 (-2,-2) := by
  have a : Agrees ExtendC3.rule (common 17 0) 331 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend ExtendC3.origin ExtendC3.prefix_agrees (by decide)
    (Balance.covered ExtendC3.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at17

theorem at18 (k : Nat) :
    Primitive (common 18 k) ∧
    RawEntry (common 18 k) NextC3.split 463920 NextC3.frame ∧
    AlignedWalk (common 18 k) NextC3.split 463920 NextC3.frame ∧
    Highway (fun j => orbit (common 18 k) (463920+j)) 1372 (2,-2) := by
  have a : Agrees NextC3.rule (common 18 0) 424 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextC3.origin NextC3.prefix_agrees (by decide)
    (Balance.covered NextC3.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at18

theorem at19 (k : Nat) :
    Primitive (common 19 k) ∧
    RawEntry (common 19 k) NineteenC3.split 578165 NineteenC3.frame ∧
    AlignedWalk (common 19 k) NineteenC3.split 578165 NineteenC3.frame ∧
    Highway (fun j => orbit (common 19 k) (578165+j)) 1452 (2,2) := by
  have a : Agrees NineteenC3.rule (common 19 0) 462 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NineteenC3.origin NineteenC3.prefix_agrees (by decide)
    (Balance.covered NineteenC3.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at19

end EightC3
