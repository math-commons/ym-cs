import LevelCenterLast
/-!
# A fourth power of the log level is affordable at the last comparison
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
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}
variable {u₀ : ℝ} {b₁ : ℕ}
variable {B : Schedule} {F : Logs} {L H : ℝ}
variable {p₀ : PhaseConstants} {ρ J : ℝ} {ht : 0 < t} {Q : Shape3 → Prop}
variable {Y : Shape3 → ℕ → Record}
variable {E : ℝ}

def slackLog (E : ℝ) (k : ℕ) := E * (log (k:ℝ))^4

theorem log_budget (hσ : 0 < σ) (he : 0 < E) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ slackLog E k ∧ 80 * slackLog E k ≤ σ*k := by
  have c := ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).pow
    (show 0 < (4:ℕ) by decide)).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t₀ : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [c.bound (by positivity : 0 < σ/(80*E)),
    t₀.eventually (eventually_ge_atTop (max 1 (1/E)))] with k h w
  have a₀ := le_self_pow₀ (le_max_left _ _ |>.trans w) (show (4:ℕ) ≠ 0 by decide)
  have a₁ := (le_max_right _ _ |>.trans w).trans a₀
  refine ⟨(div_le_iff₀' he).mp a₁,?_⟩
  simp only [Function.comp_apply, Real.norm_eq_abs] at h
  have x : 0 ≤ (k:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast x,show (1:ℝ)/4*(↑(4:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one,abs_of_nonneg x,div_mul_eq_mul_div] at h
  have b₀ := (le_div_iff₀ (by positivity : 0 < 80*E)).mp ((le_abs_self _).trans h)
  unfold slackLog
  linarith only [b₀]

theorem log_room (hD : 0 < D) (hθ : 0 < θ) (he : 0 < E) (c₀ : ℝ) (hc : 0 ≤ c₀) :
    ∀ᶠ k : ℕ in atTop, c₀ * (216*(height D θ k:ℝ)^3) ≤ slackLog E k / 2 := by
  have t₀ : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Level.large hD hθ,t₀.eventually
    (eventually_ge_atTop (c₀ * 432 * (2*D/θ)^3/E))] with k h u
  have i₀ := (Level.round hθ h.1).2.2.2
  have j₀ : (height D θ k:ℝ) ≤ 2*D/θ * log (k:ℝ) :=
    i₀.trans_eq (by unfold Level.u; ring)
  have l₀ : 0 ≤ log (k:ℝ) := (show 0 ≤ c₀ * 432 * (2*D/θ)^3/E by positivity).trans u
  have b₀ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp u) (pow_nonneg l₀ 3)
  have b₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j₀ 3) hc
  unfold slackLog
  linarith only [b₀,b₁]

#print axioms log_budget
#print axioms log_room

end YMCS.Level.PureGuard
