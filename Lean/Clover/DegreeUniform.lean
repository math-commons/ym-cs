import DegreeCap
/-!
# Linear degree and the normalizer cost hold uniformly on the chosen grids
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

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

open HaarCost

lemma order_le (hβ : 1 ≤ β) (t : 2*exp 1+10*σ ≤ β) :
    order β (σ*β) ≤ degree β := by
  apply Nat.ceil_mono
  have a := mul_le_mul_of_nonneg_right t (zero_le_one.trans hβ)
  refine le_trans ?_ (pow_le_pow_right₀ hβ (by decide : 2 ≤ 10))
  nlinarith only [a]

theorem fits (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      Fits (site g.scheme R 0) (betaAt g.scheme 0) (speed g σ) := by
  have v := growth hd ht
  filter_upwards [Replica.uniform l hd ht hσ,Probe.uniform l hd ht
      (by positivity : 0 < σ/8),Replica.priced l hd ht hσ,
    v.eventually (eventually_ge_atTop 1),
    v.eventually (eventually_ge_atTop (2*exp 1+10*σ)),
    Replica.allowance hd ht hσ 216 1] with k u₀ u₁ p₀ b₁ b₂ u₂
  intro g R sz
  have s := p₀ g R sz
  refine ⟨u₀ g R sz,s.large,?_,?_,?_⟩
  · rw [speed,HaarCost.terminal_eq g]
    exact order_le b₁ b₂
  · have a : Forest.count (site g.scheme R 0) ≤ 216*(g.scheme.H:ℝ)^3 := by
      simpa using site_volume g.scheme R 0 sz
    have y := s.large
    rw [speed,HaarCost.terminal_eq g] at y ⊢
    have c : 1 ≤ linkCost 1 σ (HaarCost.terminal D θ k) := by
      unfold linkCost
      linarith only [hσ,Real.log_nonneg b₁]
    unfold Probe.Links
    rw [costLog,mul_comm ((Level.height D θ k:ℝ)^3) 216] at u₂
    rw [Forest.count_link]
    refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤3)).trans ?_
    have b := (le_mul_of_one_le_right (by positivity) c).trans u₂
    exact b.trans (by linarith only [y,Real.add_one_le_exp (σ*HaarCost.terminal D θ k)])
  · have a := (u₁ g R sz).kernel
    rw [speed,show σ*betaAt g.scheme 0/8=(σ/8)*betaAt g.scheme 0 by ring]
    exact a

#print axioms fits

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

