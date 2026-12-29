import ReplicaTruncate
/-!
# The clipped polynomial has a uniform inner volume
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

lemma inner_pow (pos : 1 ≤ (N:ℝ)) (g : SU) (h : defect g ≤ (N:ℝ)⁻¹^2) :
    1/2 ≤ soft g ^ N := by
  have p : (0:ℝ) < N := zero_lt_one.trans_le pos
  have a : (N:ℝ) * defect g ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h p.le).trans
    rw [sq, ← mul_assoc, mul_inv_cancel₀ p.ne', one_mul]
    exact inv_le_one_of_one_le₀ pos
  apply le_trans _ (one_add_mul_sub_le_pow (le_trans (by norm_num : (-1:ℝ)≤0)
    (q_range g).1) N)
  unfold soft
  linarith only [a]

lemma inside (pos : 1 ≤ (N:ℝ)) (v : V ∈ box M ((N:ℝ)⁻¹^2)) :
    (1/2:ℝ) ^ Fintype.card (Links M) ≤ overlap N V := by
  rw [overlap,← card_univ,← prod_const]
  refine prod_le_prod (fun _ _ => by norm_num) fun i _ => inner_pow pos _ ?_
  have q₀ := v i (Set.mem_univ i)
  simp only [mem_univ, ↓reduceIte] at q₀
  exact q₀

theorem lower (M : Shape) (pos : 1 ≤ (N:ℝ)) (h : (N:ℝ)⁻¹^2 ≤ w) :
    (1/2 * smallMass ((N:ℝ)⁻¹^2)) ^ Fintype.card (Links M) ≤
      (clipped M w N).real Set.univ := by
  have subset : box M ((N:ℝ)⁻¹^2) ⊆ box M w := by
    intro V e i _
    have a := e i (Set.mem_univ i)
    simp only [mem_univ, ↓reduceIte] at a ⊢
    exact le_trans (show defect (V i) ≤ _ from a) h
  have u : Integrable (overlap N) (prior M) :=
    (overlap_cont _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [total,mul_pow, ← mass, mul_comm]
  refine (le_trans ?_ (setIntegral_mono_set u.integrableOn
    (Eventually.of_forall fun V => (overlap_unit _ V).1) (Eventually.of_forall fun _ => @subset _)))
  have p := integral_mono_ae (integrable_const (μ:=localHaar M ((N:ℝ)⁻¹^2))
      ((1/2:ℝ)^Fintype.card (Links M))) u.restrict
    ((ae_restrict_mem (Patch.center_meas (N:=M) univ ((N:ℝ)⁻¹^2))).mono fun _ hV => inside pos hV)
  rw [integral_const, smul_eq_mul] at p
  exact p

#print axioms lower

end Replica

end Probe
end YMCS.Level.PureGuard

