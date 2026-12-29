import ProbeOverhead
/-!
# Uniform mesh conditions for all the target shapes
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

theorem uniform (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      GridReady g R σ := by
  obtain ⟨b,pb⟩ := Forest.prices (show (0:ℝ)<1 by norm_num)
  have grow := growth hd ht
  filter_upwards [grow.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop (6*(σ+1)*exp 8)),
    (grow.const_mul_atTop hσ).eventually (eventually_ge_atTop 20),
    sublinear hd ht hσ 216 b] with k u₀ u₁ u₂ u₃
  intro g R sz
  rw [GridReady,speed,HaarCost.terminal_eq g]
  refine enough pb u₀ hσ u₁ u₂ (le_trans ?_ u₃)
  have a : Forest.count (site g.scheme R 0) ≤ 216*(g.scheme.H:ℝ)^3 := by
    simpa using site_volume g.scheme R 0 sz
  have c : 0 ≤ linkCost b σ (HaarCost.terminal D θ k) := by
    unfold linkCost
    linarith only [pb.price,hσ,Real.log_nonneg u₀]
  unfold Links
  rw [costLog,Forest.count_link,mul_comm ((Level.height D θ k:ℝ)^3) 216]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) c

#print axioms uniform

end Probe
end YMCS.Level.PureGuard
