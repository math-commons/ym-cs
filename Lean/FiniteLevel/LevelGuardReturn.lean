import LevelGuardScreen
/-!
# Returning through the saturated tree window needs only the small-output chart
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.Noise

open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M : Shape} {r ρ s b a u : ℝ}


variable {Q : Set (Field M)} {P : Comparison.Window.Sweep l M} {p t : ℝ}

theorem back (C : Comparison.Window.Chart Q t P) (frames : SmallFrames p s M)
    (domain : ∀ V, Small p V → V ∈ Q)
    (smooth : ∀ V, Small p V → ∀ X ∈ Comparison.Window.balls l M t, Small a (P V X)) :
    ReturnBound (restrictTo C.window u b) s a := by
  intro U V y h
  have e : (project l M U,V) ∈ (restrictTo C.window u b).region := by
    by_contra z
    have w := Set.indicator_of_notMem z (fun _ => (1:ℝ))
    exact zero_ne_one (w.symm.trans y)
  obtain ⟨g,i⟩ := frames V h
  have w := (C.window.frames g _ _ (on_project l M U)).mpr e.1
  obtain ⟨X,m,v⟩ := (C.exact (domain _ i) _).mp w
  have o := smooth _ i X m
  rw [v] at o
  refine ⟨expand l M g * frame l M U,?_⟩
  have j : rotate (expand l M g * frame l M U) U =
      rotate (expand l M g) (project l M U) := by
    funext e
    simp [project,rotate,_root_.mul_inv_rev,mul_assoc]
  rwa [j]

#print axioms back

end YMCS.Level.Noise
