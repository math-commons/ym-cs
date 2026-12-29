import TwinAlternatives
/-!
# The graded price is available on the actual five and eight box grids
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

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

open HaarCost SiteCut.Paired

structure Priced (g : Grid D θ K₀ l.val) (R : Shape3) (σ : ℝ) : Prop where
  even : SiteCut.EvenBox (site g.scheme R 0)
  large : 1024 ≤ speed g σ
  fee : ∃ r : ℕ, 0 < r ∧ Signal.penalty (site g.scheme R 0) (betaAt g.scheme 0) r ≤
    exp (speed g σ/32)

lemma heights (hd : 0 < D) (ht : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, 4 ≤ Level.height D θ k := by
  have u := log_grows.eventually (eventually_ge_atTop (4*θ/D))
  filter_upwards [u] with k h
  have a : 4*θ ≤ Level.u D k := (div_le_iff₀' hd).mp h
  have b : 2 ≤ Level.u D k / (2*θ) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [a])
  have c : 2 ≤ ⌈Level.u D k / (2*θ)⌉₊ := by exact_mod_cast b.trans (Nat.le_ceil _)
  unfold Level.height
  omega

theorem priced (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      Priced g R σ := by
  have w := growth hd ht
  filter_upwards [heights hd ht,w.eventually (eventually_ge_atTop 1),
    (w.const_mul_atTop hσ).eventually (eventually_ge_atTop 1024),
    allowance hd ht hσ 216 1] with k u₀ u₁ u₂ u₃
  intro g R sz
  refine ⟨even_mesh g u₀ R 0,?_,?_⟩
  · rw [speed,HaarCost.terminal_eq g]; exact u₂
  rw [speed,HaarCost.terminal_eq g]
  refine Signal.margin _ u₁ u₂ hσ.le (le_trans ?_ u₃)
  have a : Forest.count (site g.scheme R 0) ≤ 216*(g.scheme.H:ℝ)^3 := by
    simpa using site_volume g.scheme R 0 sz
  have c : 0 ≤ linkCost 1 σ (HaarCost.terminal D θ k) := by
    unfold linkCost
    linarith only [hσ,Real.log_nonneg u₁]
  unfold Signal.SlotE
  rw [costLog,Forest.count_link,mul_comm ((Level.height D θ k:ℝ)^3) 216]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) c

#print axioms priced

end Replica

end Probe
end YMCS.Level.PureGuard

