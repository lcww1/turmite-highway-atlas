import Four
import Via479
import Shared
import Shared15x265
import Order265
import Carry13x265
import Carry14x265

/-! One suffix shared by five different reference lengths. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Third
open Reachability
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def suffix := Lift.literal 206 [0, 1, 2, 5, 7, 11, 12, 13, 14, 18, 19, 20, 22, 23, 26, 27, 29, 30, 39, 40, 42, 46, 47, 48, 53, 54, 56, 58, 63, 64, 66, 67, 73, 81, 82, 87, 91, 92, 94, 95, 97, 101, 102, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 122, 124, 127, 129, 130, 136, 137, 138, 141, 147, 148, 149, 150, 152, 153, 154, 155, 156, 157, 158, 160, 161, 162, 164, 171, 172, 175, 176, 178, 184, 190, 194, 196, 198, 199]
def bound (n : Nat) := 6*n-3+207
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
    (List.range 112).any fun j =>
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

theorem unchanged : Agrees Four.suffix suffix 181 := CheckPrefix.sound (by decide +kernel)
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
    RawEntry (common 16 k) Via479.split 211380 Via479.frame ∧
    AlignedWalk (common 16 k) Via479.split 211380 Via479.frame ∧
    Highway (fun j => orbit (common 16 k) (211380+j)) 1212 (2,-2) := by
  have a : Agrees Via479.rule (common 16 0) 300 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Via479.origin Via479.prefix_agrees (by decide)
    (Balance.covered Via479.bounded) (preserves (by decide) a k)
  exact ⟨prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms at16


-- In the shorter spelling the first seven leading left turns supply
-- the final seven reads when the rule wraps.
def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+200)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩

theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+200 := by simp [cut]

theorem cut12 :
    Primitive (cut 12) ∧
    RawEntry (cut 12) Order265.split 22230 Order265.frame ∧
    AlignedWalk (cut 12) Order265.split 22230 Order265.frame ∧
    Highway (fun j => orbit (cut 12) (22230+j)) 892 (2,-2) := by
  have a : Agrees Order265.rule (cut 12) 133 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Order265.origin Order265.prefix_agrees (by decide)
    (Balance.covered Order265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut12

theorem cut13 :
    Primitive (cut 13) ∧
    RawEntry (cut 13) Carry13x265.split 115283 Carry13x265.frame ∧
    AlignedWalk (cut 13) Carry13x265.split 115283 Carry13x265.frame ∧
    Highway (fun j => orbit (cut 13) (115283+j)) 972 (2,2) := by
  have a : Agrees Carry13x265.rule (cut 13) 227 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry13x265.origin Carry13x265.prefix_agrees (by decide)
    (Balance.covered Carry13x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut13

theorem cut14 :
    Primitive (cut 14) ∧
    RawEntry (cut 14) Carry14x265.split 46650 Carry14x265.frame ∧
    AlignedWalk (cut 14) Carry14x265.split 46650 Carry14x265.frame ∧
    Highway (fun j => orbit (cut 14) (46650+j)) 1052 (2,-2) := by
  have a : Agrees Carry14x265.rule (cut 14) 181 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry14x265.origin Carry14x265.prefix_agrees (by decide)
    (Balance.covered Carry14x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut14

theorem cut15 :
    Primitive (cut 15) ∧
    RawEntry (cut 15) Shared15x265.split 231227 Shared15x265.frame ∧
    AlignedWalk (cut 15) Shared15x265.split 231227 Shared15x265.frame ∧
    Highway (fun j => orbit (cut 15) (231227+j)) 1132 (2,2) := by
  have a : Agrees Shared15x265.rule (cut 15) 268 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Shared15x265.origin Shared15x265.prefix_agrees (by decide)
    (Balance.covered Shared15x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut15

theorem cut16 :
    Primitive (cut 16) ∧
    RawEntry (cut 16) Via479.split 211380 Via479.frame ∧
    AlignedWalk (cut 16) Via479.split 211380 Via479.frame ∧
    Highway (fun j => orbit (cut 16) (211380+j)) 1212 (2,-2) := by
  have a : Agrees Via479.rule (cut 16) 300 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Via479.origin Via479.prefix_agrees (by decide)
    (Balance.covered Via479.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut16
end Third
