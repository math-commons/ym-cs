import PeakChordFace
/-!
# Uniform chart and order two speed of the plaquette throughout a chord
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}

theorem Chart.bridge_chart (p : Chart U r) (q₀ : Chart W r)
    (hr : 0 < r) (sm : r ≤ 1/4) (u₀ : Interval 0 t) :
    Chart (bridge U W t) (20*r) := by
  constructor
  · intro e
    have z : Ends r (U e) (W e) := ⟨p.links e,q₀.links e⟩
    exact (z.position sm u₀).trans (by linarith only [hr])
  intro x i j
  exact (p.bridge_face q₀ sm u₀ x i j).trans (by linarith only [sq_nonneg r])

theorem Chart.bridge_change (p : Chart U r) (q₀ : Chart W r)
    (hr : 0 < r) (sm : r ≤ 1/4) (u₀ : Interval s t) (x : Site M) (i j : Axis) :
    op.d (Torus.face (bridge U W t) x i j) (Torus.face (bridge U W s) x i j) ≤
      2000*(t-s)*r^2 := by
  have d := u₀.diff
  refine (face_speed _ _ x i j).trans ?_
  have z := mul_le_mul (p.bridge_face q₀ sm u₀.prefix x i j)
    (p.bridge_travel q₀ sm u₀ x j i) (norm_nonneg _) (by positivity)
  refine (add_le_add (p.bridge_gap q₀ sm u₀ x i j) z).trans ?_
  have v : 0 ≤ (t-s)*r^2 := by positivity
  linarith only [v,mul_le_mul_of_nonneg_left sm v]

theorem sine_lip (g f : SU) : ‖sine g - sine f‖ ≤ op.d g f := by
  rw [← lie_isometry,lie_sub,← project_sine,← project_sine,← map_sub]
  exact (project_le _).trans_eq (chord_diff g f)

#print axioms Chart.bridge_chart
#print axioms Chart.bridge_change
#print axioms sine_lip

end YMCS.Peak.Lattice
