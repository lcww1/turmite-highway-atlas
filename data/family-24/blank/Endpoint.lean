import TurmiteLean.Highways.SingleRight.Observe
import Parts.Five1679

/-!
Expose the final grid of the last part as a definition. The last part alone
only certifies a transition. BlankProof must supply the chain from start 1984.
-/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace AtlasBlankFive
open KernelMachine

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def choice : Second.Split 3 := ⟨0,1,0,0,0,3,rfl,rfl,rfl⟩
def base : Frame := ⟨(1083,-1441), .east⟩
def target : Compression.Reading :=
  ⟨5,8817704198,base,.south,true,Second.area.map (Second.paint choice),
   0,1,0,0,0,3,332,(2,-2)⟩

theorem entry_of_match {s : State} (h : target.MatchesAt s Second.area Second.zone) :
    Second.Entry choice base s := by
  obtain ⟨p,f,colors,clear⟩ := h
  refine ⟨p,f,?_⟩
  intro x hx
  by_cases a : x ∈ Second.area
  · change Second.area.map (fun p => s.symbols (base.place p)) =
        Second.area.map (Second.paint choice) at colors
    have val := List.map_inj_left.mp colors x a
    simpa only [Second.seed,a,↓reduceIte] using val
  · change s.symbols (target.frame.place x) = _
    rw [clear x hx a]
    simp [Second.seed,a]

theorem entry_of_recorded (h : target.Recorded) :
    Second.Entry choice base (orbit (word 3) 8817704198) := by
  have same : target.other = true := rfl
  unfold Compression.Reading.Recorded at h
  simp only [same, ite_true] at h
  exact entry_of_match h

theorem record_from_run {z : Grid} (h : iterate 3 1761316214 (start 1984) = z)
    (ok : z.ok = true) (obs : observe target 690 1984 (finish 3 z) = true) : target.Recorded :=
  confirm target 1984 690 1761316214 (by decide) h ok obs

open Lean Elab Command in
run_cmd do
  let info ← getConstInfo ``fivePart1679
  unless info.type.isAppOfArity ``Quick.Block 4 do throwError "expected the final block"
  let g := info.type.appArg!
  liftCoreM <| addDecl (.defnDecl {name := `endFive, type := mkConst ``Grid, value := g, levelParams := [], hints := .abbrev, safety := .safe})

theorem end_test : observe target 690 1984 (finish 3 endFive) = true := by
  decide +kernel

theorem from_chain (h : iterate 3 1761316214 (start 1984) = endFive) :
    Second.Entry choice base (orbit (word 3) 8817704198) :=
  entry_of_recorded (record_from_run h (by rfl) end_test)

#print axioms end_test
#print axioms from_chain
end AtlasBlankFive
