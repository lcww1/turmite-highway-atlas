import SevenMin3x1
import NineteenMin3x1
import SixMin3
import NextMin3x1
import Top180
import NextMin3
import Short
import Case180x1
import Shared
import Branch1
import Order265
import Carry13x265
import Carry14x265

/-! One suffix shared by eight different reference lengths. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace EightMin3x1
open Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def suffix := Lift.literal 355 [0, 1, 2, 5, 7, 11, 12, 13, 14, 18, 19, 20, 22, 23, 26, 27, 29, 30, 39, 40, 42, 46, 47, 48, 53, 54, 56, 58, 63, 64, 66, 67, 73, 81, 82, 87, 91, 92, 94, 95, 97, 101, 102, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 122, 124, 127, 129, 130, 136, 137, 138, 141, 147, 148, 149, 150, 153, 157, 158, 160, 162, 167, 168, 171, 172, 173, 174, 175, 177, 179, 180, 181, 183, 186, 187, 188, 189, 190, 192, 194, 195, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 211, 213, 214, 215, 217, 218, 219, 221, 222, 228, 231, 232, 234, 240, 243, 245, 246, 248, 249, 252, 253, 254, 255, 256, 257, 259, 260, 262, 263, 264, 268, 270, 271, 272, 274, 277, 278, 279, 282, 285, 290, 291, 292, 293, 297, 301, 302, 303, 304, 305, 308, 309, 310, 314, 315, 317, 318, 319, 320, 327, 330, 332, 333, 334, 335, 336, 337, 338, 339, 341, 342, 343, 347, 349, 353]
def bound (n : Nat) := 6*n-3+356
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

theorem unchanged : Agrees SevenMin3x1.suffix suffix 306 := CheckPrefix.sound (by decide +kernel)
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
    RawEntry (common 15 k) Branch1.split 217575 Branch1.frame ∧
    AlignedWalk (common 15 k) Branch1.split 217575 Branch1.frame ∧
    Highway (fun j => orbit (common 15 k) (217575+j)) 1132 (2,2) := by
  have a : Agrees Branch1.rule (common 15 0) 267 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Branch1.origin Branch1.prefix_agrees (by decide)
    (Balance.covered Branch1.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at15

theorem at16 (k : Nat) :
    Primitive (common 16 k) ∧
    RawEntry (common 16 k) Case180x1.split 252114 Case180x1.frame ∧
    AlignedWalk (common 16 k) Case180x1.split 252114 Case180x1.frame ∧
    Highway (fun j => orbit (common 16 k) (252114+j)) 1212 (-2,2) := by
  have a : Agrees Case180x1.rule (common 16 0) 298 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Case180x1.origin Case180x1.prefix_agrees (by decide)
    (Balance.covered Case180x1.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at16

theorem at17 (k : Nat) :
    Primitive (common 17 k) ∧
    RawEntry (common 17 k) NextMin3.split 343721 NextMin3.frame ∧
    AlignedWalk (common 17 k) NextMin3.split 343721 NextMin3.frame ∧
    Highway (fun j => orbit (common 17 k) (343721+j)) 1292 (-2,-2) := by
  have a : Agrees NextMin3.rule (common 17 0) 334 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextMin3.origin NextMin3.prefix_agrees (by decide)
    (Balance.covered NextMin3.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at17

theorem at18 (k : Nat) :
    Primitive (common 18 k) ∧
    RawEntry (common 18 k) NextMin3x1.split 401068 NextMin3x1.frame ∧
    AlignedWalk (common 18 k) NextMin3x1.split 401068 NextMin3x1.frame ∧
    Highway (fun j => orbit (common 18 k) (401068+j)) 1372 (2,-2) := by
  have a : Agrees NextMin3x1.rule (common 18 0) 411 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextMin3x1.origin NextMin3x1.prefix_agrees (by decide)
    (Balance.covered NextMin3x1.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at18

theorem at19 (k : Nat) :
    Primitive (common 19 k) ∧
    RawEntry (common 19 k) NineteenMin3x1.split 596107 NineteenMin3x1.frame ∧
    AlignedWalk (common 19 k) NineteenMin3x1.split 596107 NineteenMin3x1.frame ∧
    Highway (fun j => orbit (common 19 k) (596107+j)) 1452 (2,2) := by
  have a : Agrees NineteenMin3x1.rule (common 19 0) 467 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NineteenMin3x1.origin NineteenMin3x1.prefix_agrees (by decide)
    (Balance.covered NineteenMin3x1.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at19

end EightMin3x1
