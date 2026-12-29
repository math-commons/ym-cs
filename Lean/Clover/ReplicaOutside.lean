import ReplicaWindow
/-!
# Exponential suppression off the product of link balls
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

lemma shell (W V : Field M) (e : V ∉ hits W w) :
    ∃ i, w < defect (V i * (W i)⁻¹) := by
  by_contra! bad
  apply e
  intro i _
  simp only [mem_univ, ↓reduceIte]
  exact bad i

theorem exterior (n₀ : 8*S ≤ (N:ℝ)*w/2) (W V : Field M) (e : V ∉ hits W w) :
    overlap N (V*W⁻¹) ≤ exp (-(8*S)) := by
  obtain ⟨i,p⟩ := shell W V e
  let x := V*W⁻¹
  have a : overlap N x ≤ soft (x i)^N := by
    rw [overlap,← prod_erase_mul _ _ (mem_univ i)]
    exact mul_le_of_le_one_left (pow_nonneg (q_range _).1 _)
      (prod_le_one (fun _ _ => pow_nonneg (q_range _).1 _)
        (fun _ _ => pow_le_one₀ (q_range _).1 (q_range _).2))
  have b : soft (x i) ≤ exp (-(w/2)) := by
    change w < defect (x i) at p
    unfold soft
    linarith only [p, Real.add_one_le_exp (-(w/2))]
  refine a.trans ((pow_le_pow_left₀ (q_range _).1 b N).trans ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [n₀]

lemma integrable (N : ℕ) (I : Laws M) (W : Field M) :
    Integrable (fun V => (overlap N (V*W⁻¹):ℂ)*I.a V) (prior M) := by
  have f : Continuous (fun V => (overlap N (V*W⁻¹):ℂ)) :=
    Complex.continuous_ofReal.comp ((overlap_cont _ _).comp (continuous_id.mul continuous_const))
  apply I.ia.bdd_mul (c:=1) f.aestronglyMeasurable
  exact Eventually.of_forall fun V => by
    rw [Complex.norm_real,Real.norm_of_nonneg (overlap_unit _ _).1]
    exact (overlap_unit _ _).2

theorem outside (n₀ : 8*S ≤ (N:ℝ)*w/2) (W : Field M) (I : Laws M) :
    ‖∫ V in (hits W w)ᶜ, (overlap N (V*W⁻¹):ℂ)*I.a V ∂prior M‖ ≤
      exp (-(8*S)) * I.mass := by
  have t : MeasurableSet (hits W w) := (Patch.neighborhood _ _ W).1
  refine (norm_integral_le_integral_norm _).trans
    (le_trans (integral_mono_ae (integrable N I W).norm.restrict
      (I.ia.norm.const_mul (exp (-(8*S)))).restrict ?_) ?_)
  · filter_upwards [ae_restrict_mem t.compl] with V hV
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (overlap_unit _ _).1]
    exact mul_le_mul_of_nonneg_right (exterior n₀ W V hV) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral I.ia.norm (Eventually.of_forall fun _ => norm_nonneg _)) (exp_pos _).le

#print axioms exterior
#print axioms outside

end Replica

end Probe
end YMCS.Level.PureGuard

