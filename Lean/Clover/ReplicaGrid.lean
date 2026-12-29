import ReplicaDegree
/-!
# All eligible meshes satisfy the polynomial resolution conditions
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

open HaarCost
structure Equipped (M : Shape) (β S : ℝ) : Prop extends Probe.Ready M β S where
  outer : 8*S ≤ (degree β:ℝ)*width β/2
  inner : exp (-(S/8)) ≤ (clipped M (width β) (degree β)).real Set.univ

lemma allowance (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) (v b : ℝ) :
    ∀ᶠ k : ℕ in atTop, costLog D θ b σ v k ≤ σ*terminal D θ k/32 := by
  let E := |36 * (D/θ)^3*v|+1
  have he : 0 < E := by unfold E; positivity
  have bound : 36*(D/θ)^3*v < E := by unfold E; linarith only [le_abs_self (36*(D/θ)^3*v)]
  have t₁ := (Probe.limit hd ht v b σ).eventually (gt_mem_nhds bound)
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

theorem uniform (l : ℕ+) (hd : 0 < D) (ht : 0 < θ) (hσ : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D θ k l.val) (R : Shape3), faces R ≤ 648 →
      Equipped (site g.scheme R 0) (betaAt g.scheme 0) (speed g σ) := by
  obtain ⟨b,pb⟩ := Forest.prices (show (0:ℝ)<1 by norm_num)
  have grow := growth hd ht
  filter_upwards [Probe.uniform l hd ht hσ,grow.eventually (eventually_ge_atTop 2),
    grow.eventually (eventually_ge_atTop (16*σ)),
    allowance hd ht hσ 216 b] with k u₂ u₀ u₁ u₃
  intro g R sz
  refine ⟨u₂ g R sz,?_,?_⟩
  · rw [speed,HaarCost.terminal_eq g]
    exact suppress u₀ u₁
  rw [speed,HaarCost.terminal_eq g]
  refine reserve pb u₀ hσ (le_trans ?_ u₃)
  have a : Forest.count (site g.scheme R 0) ≤ 216*(g.scheme.H:ℝ)^3 := by
    simpa using site_volume g.scheme R 0 sz
  have c : 0 ≤ linkCost b σ (HaarCost.terminal D θ k) := by
    unfold linkCost
    linarith only [pb.price,hσ,Real.log_nonneg (show 1 ≤ HaarCost.terminal D θ k by linarith only [u₀])]
  unfold Links
  rw [costLog,Forest.count_link,mul_comm ((Level.height D θ k:ℝ)^3) 216]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num)) c

#print axioms uniform

end Replica

end Probe
end YMCS.Level.PureGuard

