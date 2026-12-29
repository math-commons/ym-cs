import LevelTiltBand
/-!
# Uniform phase budget on the same grids as the signed real comparison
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

def PhaseConstants.Funded (p₀ : PhaseConstants) (k : ℕ) (B : Schedule) (s σ : ℝ) (d : ℕ) :=
  ∀ S, faces S ≤ 648 → ∀ j, p₀.Fits k (site B S j) s (betaAt B j)
    (σ * betaAt B j / (B.ell:ℝ)^d / 2)

theorem PhaseConstants.Band.funded (b₁ : p₀.Band θ) (hθ : 0 < θ) (hD : 0 < D)
    (l : ℕ+) (hs : 0 < s) (hσ : 0 < σ) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid D θ k l.val, p₀.Funded k g.scheme s σ d := by
  have pl : 0 < (l.val:ℝ) := by exact_mod_cast l.prop
  let u₀ := σ/(4*(l.val:ℝ)^d)
  have z₀ : 0 < u₀ := by unfold u₀; positivity
  filter_upwards [late_log z₀, late_height hD hθ (p₀.K*p₀.rate*216/u₀),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (16/s))] with k small high large
  intro g S sz j
  let t₀ := betaAt g.scheme j
  obtain ⟨p₁,a₁,m₀⟩ := b₁.at_grid g j
  have h : 1 ≤ t₀ := (show 1 ≤ (k:ℝ) by exact_mod_cast (le_trans (by decide : 1 ≤ 2) g.level)).trans a₁
  refine ⟨tall_site g.scheme.many S j,h,(div_le_iff₀' hs).mp (large.trans a₁),m₀,?_⟩
  have h₀ : p₀.K * (p₀.rate * (216*(g.scheme.H:ℝ)^3)) ≤ u₀ * k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ z₀] at high
    change p₀.K * (p₀.rate * (216*(height D θ k:ℝ)^3)) ≤ _
    linarith only [high]
  have sc : 0 ≤ p₀.scale k t₀ := mul_nonneg p₀.coeff.le (sq_nonneg _)
  have vol : p₀.scale k t₀ * (p₀.rate * Forest.count (site g.scheme S j)) ≤ u₀*t₀ := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (site_volume g.scheme S j sz) p₀.rate_nonneg) sc).trans ?_
    rw [← mul_assoc p₀.rate]
    exact square_price (positive _ _) p₁ (by positivity) z₀.le h₀
  have lg : p₀.scale k t₀ * (9/2 * log t₀) ≤ u₀*t₀ :=
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) (Real.log_nonneg h)) m₀).trans (small _ a₁)
  rw [cost_eq,mul_add]
  refine (add_le_add vol lg).trans_eq ?_
  change u₀*t₀ + u₀*t₀ = σ*t₀/(l.val:ℝ)^d/2
  unfold u₀
  ring

#print axioms PhaseConstants.Band.funded

end YMCS.Level.PureGuard
