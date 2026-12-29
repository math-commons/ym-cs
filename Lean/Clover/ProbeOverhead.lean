import ProbeCapacity
/-!
# The exact limiting product-ball charge per fourth power of log level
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

namespace Probe
variable {S K B : ℝ}

open HaarCost

def costLog (D θ b σ v : ℝ) (k : ℕ) :=
  3 * ((Level.height D θ k:ℝ)^3 * v) * linkCost b σ (terminal D θ k)

theorem growth (hd : 0 < D) (ht : 0 < θ) :
    Tendsto (terminal D θ) atTop atTop := by
  have w : Tendsto (fun k => π*Level.ratio D θ k) atTop (𝓝 (π*θ)) :=
    tendsto_const_nhds.mul (ratio_limit hd ht)
  unfold HaarCost.terminal
  simp only [div_eq_mul_inv]
  exact tendsto_natCast_atTop_atTop.atTop_mul_pos (by positivity : 0 < (π*θ)⁻¹)
    (w.inv₀ (by positivity))

theorem limit (hd : 0 < D) (ht : 0 < θ) (v b σ : ℝ) :
    Tendsto (fun k => costLog D θ b σ v k / (levelLog k)^4) atTop
      (𝓝 (36 * (D/θ)^3 * v)) := by
  have p := (((height_limit hd ht).pow 3).mul (tendsto_const_nhds (x:=v))).const_mul 3
  have a₀ := (tendsto_const_nhds (x := σ+1+b)).div_atTop log_grows
  have q₀ := a₀.add ((terminal_log hd ht).const_mul 12)
  have u := p.mul q₀
  rw [show 3*((D/θ)^3*v)*(0+12*1) = 36 * (D/θ)^3*v by ring] at u
  refine u.congr' ?_
  filter_upwards [log_pos] with k hk
  unfold costLog linkCost
  field_simp

lemma sublinear (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) (v b : ℝ) :
    ∀ᶠ k : ℕ in atTop, costLog D θ b σ v k ≤ σ*terminal D θ k/8 := by
  let E := |36 * (D/θ)^3*v|+1
  have he : 0 < E := by unfold E; positivity
  have bound : 36*(D/θ)^3*v < E := by unfold E; linarith only [le_abs_self (36*(D/θ)^3*v)]
  have t₁ := (limit hd ht v b σ).eventually (gt_mem_nhds bound)
  have c : 0 < σ/(2*π*θ) := by positivity
  have t₂ := log_budget c he
  have t₃ := ratio_limit hd ht
  filter_upwards [t₁,t₂,t₃.eventually (lt_mem_nhds ht),
    t₃.eventually (gt_mem_nhds (by linarith : θ < 2*θ)),log_pos] with k p q a₁ a₂ p₀
  have u : costLog D θ b σ v k ≤ slackLog E k :=
    ((div_lt_iff₀ (by positivity : 0 < (levelLog k)^4)).mp p).le
  have t : σ/(2*π*θ)*k ≤ σ*terminal D θ k := by
    rw [HaarCost.terminal,div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left a₂.le pi_pos.le])
  linarith only [u,q.1,q.2,t]

#print axioms limit
#print axioms sublinear

end Probe
end YMCS.Level.PureGuard
