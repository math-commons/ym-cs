import LoopMarkedJetPair
/-!
# Removing the clipped variance from an entire row without paying for the number of slots
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open LatticePaths
variable {F : Fin n → Series (Var (fine l M) n)}
    {ψ : Fin n → Field (fine l M) → ℂ} (rep : Represents t b F ψ)
    {α : Fin n → ℂ} (ha : disk α)
variable (q₀ : Fin n → Point (fine l M) 1)
    {σ y : ℝ} (hσ : 0 ≤ σ)
    (anchor : Fin n → Site (fine l M)) {j : ℕ}
    (H₁ : Fin j → Series (Var (fine l M) n)) {Z : Series (Var M n)}
    (hn : Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L (Fin n))
      F (labels _) (labels _) anchor H₁ y s E t b ε δ O Z)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable (D₁ : Fin n → Leg (fine l M)) (a₁ c₁ : Fin n → Color)
    (f : Represents t b F (tests D₁ a₁ c₁))
    {price : Fin n → ℝ}
    (hi : Incident (outSite q₀) hσ (labels M) anchor Z price)
theorem unclip_sum {I : Type} (B : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z u : I → ℂ) (r p a c : ℝ)
    (ha : 1/2 ≤ a) (hb : |1-a| ≤ c)
    (h : ∑ i ∈ B, w i * ‖z i‖ ≤ p)
    (g : ∑ i ∈ B, w i * ‖z i - (a:ℂ) * u i‖ ≤ r) :
    ∑ i ∈ B, w i * ‖z i - u i‖ ≤ 2 * (r + c * p) := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2),div_eq_inv_mul,Finset.mul_sum]
  refine le_trans ?_ (add_le_add g (mul_le_mul_of_nonneg_left h ((abs_nonneg _).trans hb)))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,mul_left_comm c,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have f : (1/2:ℝ) = 2⁻¹ := one_div _
  refine le_trans (mul_le_mul_of_nonneg_right (f ▸ ha) (norm_nonneg _)) ?_
  have k : (a:ℂ) * (z i - u i) = (z i - a * u i) - ((1-a:ℝ):ℂ) * z i := by
    push_cast
    ring
  conv_lhs => rw [← Real.norm_of_nonneg (by linarith : 0 ≤ a),← Complex.norm_real,← norm_mul,k]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

include src in
lemma enough_variance (h : 8 * ε ≤ δ) : 1/2 ≤ factor (δ/ε) := by
  have a : 8 ≤ δ/ε := (le_div_iff₀ (physical_disc src.source).1).mpr h
  have b := (factor_bounds (radius_positive src)).2.2.2
  have c : 64/(3*(δ/ε)^2) ≤ 1/2 := by
    apply (div_le_iff₀ (by have := radius_positive src; positivity)).mpr
    nlinarith
  linarith [le_abs_self (1 - factor (δ/ε))]

include src row hb W hn mv f hi in
theorem pair_error (h : 8 * ε ≤ δ) (i : Fin n) :
    ∑ j ∈ univ.erase i, (outgoing (outSite q₀) hσ (anchor i)).val (double M i j) *
      ‖entry (double M i j) Z - lead W D₁ a₁ c₁ ε i j‖ ≤
      2 * (inheritedPrice hσ (inSite q₀) F (labels _) anchor H₁ y s ε δ i +
        64/(3*δ^2) * ε^2 * price i) := by
  obtain ⟨u,v,_⟩ := physical_disc src.source
  apply unclip_sum _ _ (fun _ => SpatialCost.pos _ _) _ _ _ _ (factor (δ/ε)) _
    (enough_variance src h) (covariance_loss (radius_positive src) ε δ u v rfl)
  · exact choose_some M i _ _ _ _ (absolute_row M i _ Z _ (hi i)) (fun _ _ => rfl)
  exact off_pair src row hb W q₀ hσ anchor H₁ hn mv D₁ a₁ c₁ f i

#print axioms unclip_sum
#print axioms enough_variance
#print axioms pair_error
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
