import PeakMetricMoment
/-!
# One uniform path price for every period, bare stiffness and blocking history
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
variable {T : Finset (Site M)}
open Filter
open scoped Topology

open YMCS.FourierMinimum
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
open YMCS.Torus.Schur.Window
open YMCS.Ward.Path
open scoped ComplexConjugate
variable {C : Schur.Cov M} {β τ : ℝ} {p : Mode M} {ζ : ℂ}

open YMCS.Level.PureGuard
open Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.HighForm.Series YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
open ScoreRows.Propagation.VacuumDensity
open Real

def rowWeight (C : Schur.Cov M) (i : Axis) (x : Site M) :=
  (plaquetteKernel C x (i+1) (i+2)).re

def plaquettePaths (C : Schur.Cov M) (i : Axis) := taps i (rowWeight C i)

theorem path_price (ht : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M}, Schur.Orbit τ M β C →
      ∀ i, pathMoment (plaquettePaths C i) ≤ K := by
  obtain ⟨a,D,ha,hd,e⟩ := spatial_plaquette ht
  refine ⟨max 0 (D*decayPrice a * Mixed.volume (a/2)),le_max_left _ _,?_⟩
  intro M β C o i
  apply le_trans _ (le_max_right _ _)
  have pr : 0 ≤ decayPrice a := by unfold decayPrice; positivity
  rw [plaquettePaths,taps_moment]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_budget (half_pos ha) (0:Site M))
    (show 0 ≤ D*decayPrice a by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have b₀ := e o 0 x (i+1) (i+2)
  rw [sub_zero] at b₀
  unfold rowWeight
  refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans b₀) (sq_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (decay_polynomial ha dist_nonneg) hd.le

#print axioms path_price

end YMCS.Peak.Lattice
