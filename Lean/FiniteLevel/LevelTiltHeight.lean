import LevelTiltLocal
/-!
# Arbitrary fixed multiples of the terminal volume are small relative to the level
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}
variable {θ σ E : ℝ} {j m : ℕ} {g : Grid D θ k l.val} {S : Shape3}

lemma late_height (hD : 0 < D) (hθ : 0 < θ) (E : ℝ) :
    ∀ᶠ k : ℕ in atTop, E * (height D θ k:ℝ)^3 ≤ k := by
  let r₀ := max 1 E
  have b₀ : 1 ≤ r₀ := le_max_left _ _
  have pr : 0 < r₀ := zero_lt_one.trans_le b₀
  have he : E ≤ r₀^3 := (le_max_right _ _).trans (le_self_pow₀ b₀ (by decide))
  filter_upwards [Level.large hD hθ, Level.room
    (show 0 < r₀*(2*D/θ) by positivity)] with k h u
  have high := (Level.round hθ h.1).2.2.2
  have hk : r₀ * (height D θ k:ℝ) ≤ r₀*(2*D/θ) * log (k:ℝ) := by
    refine (mul_le_mul_of_nonneg_left high pr.le).trans_eq ?_
    unfold Level.u
    ring
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (height D θ k:ℝ)^3)).trans
    (by rw [← mul_pow]; exact (pow_le_pow_left₀ (by positivity) hk _).trans u)

lemma late_log (he : 0 < E) :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℝ, (k:ℝ) ≤ b → 9/2 * log b ≤ E*b := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).bound
    (show 0 < E/(9/2) by positivity)
  obtain ⟨N,a₁⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (0:ℝ)))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop N)] with k high
  intro b big
  obtain ⟨q₀,i₀⟩ := a₁ b (high.trans big)
  simp only [rpow_one,Real.norm_eq_abs,abs_of_nonneg i₀] at q₀
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans q₀)
    (show (0:ℝ) ≤ 9/2 by norm_num)).trans_eq (by ring)

#print axioms late_height
#print axioms late_log

end YMCS.Level.PureGuard
