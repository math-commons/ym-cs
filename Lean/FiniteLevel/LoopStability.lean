import LoopMean
/-!
# Equal limiting operators under a growing number of controlled detours
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

open MomentCap

theorem edits (h : Refinement W β) (l : ℕ) {A B : ∀ j, Spatial (W j)} {m : ℕ → ℕ} {L : ℕ}
    (edit : ∀ᶠ j in atTop, Nonempty (Moves (A j) (B j) L (m j)))
    (few : Tendsto (fun j => (m j:ℝ)^2 * (Real.log (β j) / β j)) atTop (𝓝 0)) :
    Tendsto (fun j => expectation (β j) l
      (fun U => (↑(‖(B j).value U - (A j).value U‖^2) : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let K : ℝ := 400*(L:ℝ)^4 + 24*(2^L+1)
  have u : Tendsto (fun j => (m j:ℝ)^2 * (Real.log (β j) / β j) * (2*K)) atTop (𝓝 0) := by
    simpa only [zero_mul] using few.mul_const (2*K)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ u
  filter_upwards [edit,ready h (l:ℤ) (le_refl 0),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)] with j q a b
  have r : motion (β j) L ≤ K * (Real.log (β j) / β j) := motion_price L a.beta b a.small
  obtain ⟨t⟩ := q
  exact (t.mean a).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (m j:ℝ))).trans_eq (by ring))

theorem Converges.stable (t : Converges β l C φ P) (h : Refinement W β)
    {a b L : ℕ} {m : ℕ → ℕ}
    (edit : ∀ᶠ j in atTop, Nonempty (Moves (C j a) (C j b) L (m j)))
    (few : Tendsto (fun j => (m j:ℝ)^2 * (Real.log (β j) / β j)) atTop (𝓝 0)) :
    Joint.operator P a = Joint.operator P b := by
  let f (v : TraceBox) := ‖observe b v - observe a v‖^2
  have c : Continuous f := ((observe_cont b).sub (observe_cont a)).norm.pow 2
  have w := t.2 (fun v => (f v:ℂ)) (Complex.continuous_ofReal.comp c)
  simp only [f,observe_value] at w
  have z := tendsto_nhds_unique w ((edits h l edit few).comp t.1.tendsto_atTop)
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at z
  have eq := (integral_eq_zero_iff_of_nonneg (f:=f) (fun _ => sq_nonneg _)
    (c.integrable_of_hasCompactSupport (.of_compactSpace _))).mp z
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  filter_upwards [eq,Joint.apply_ae P a g,Joint.apply_ae P b g] with v e x y
  have r : observe b v = observe a v := sub_eq_zero.mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp e))
  rw [x,y,r]

#print axioms edits
#print axioms Converges.stable

end YMCS.Torus.WilsonLoop
