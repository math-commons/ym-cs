import MeanCommute
/-!
# A rectangle estimate in terms of plaquette count on the unrestricted spatial law
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {W : ℕ → Shape} {b : ℕ → ℝ}
variable {D : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

lemma rectangle_size (e : (N 2).val = Wall.twice d + 1) (u : Ready N β (l:ℤ) 0 0)
    (x : Plane.Base N) (r s : ℕ) :
    size e u (Spatial.box x r s) ≤ (r:ℝ)*s * Real.sqrt (2*motion β 4) := by
  rw [size,box_word]
  refine (commutator (randomLinks N) (metric (law e u)) (all_faces e u)
    _ (WilsonLoop.forward 0 r) (WilsonLoop.forward 1 s)).trans_eq ?_
  simp [WilsonLoop.forward]

theorem area_error (u : Ready N β (l:ℤ) 0 0) (x : Plane.Base N) (r s : ℕ) :
    ‖expectation β l (Spatial.box x r s).value - 1‖ ≤ ((r:ℝ)*s)^2 * motion β 4 := by
  obtain ⟨d,e⟩ := even_time u.even
  exact trace_budget e u (rectangle_size e u x r s)

theorem area (h : Refinement W b) (l : ℕ) (x : ∀ j, Plane.Base (W j))
    (r s : ℕ → ℕ) (small : Tendsto (fun j =>
      ((r j:ℝ)*s j)^2 * (Real.log (b j)/b j)) atTop (𝓝 0)) :
    Tendsto (fun j => expectation (b j) l (Spatial.box (x j) (r j) (s j)).value) atTop (𝓝 1) :=
  vanish h l (fun j => Spatial.box (x j) (r j) (s j)) _ (fun _ => by positivity)
    (Eventually.of_forall fun _ u => area_error u _ _ _) small

theorem area_identity (t : Converges b l D φ P) (h : Refinement W b) (i : ℕ)
    (x : ∀ j, Plane.Base (W j)) (r s : ℕ → ℕ)
    (box : ∀ᶠ j in atTop, D j i = Spatial.box (x j) (r j) (s j))
    (small : Tendsto (fun j => ((r j:ℝ)*s j)^2 * (Real.log (b j)/b j)) atTop (𝓝 0)) :
    Joint.operator P i = 1 := by
  apply t.identity
  refine (area h l x r s small).congr' ?_
  filter_upwards [box] with j e
  rw [e]

#print axioms rectangle_size
#print axioms area_error
#print axioms area
#print axioms area_identity

end YMCS.Torus.WilsonLoop.Average
