import DegreeRead
/-!
# An exponentially small product error on the actual terminal field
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

structure Fits (M : Shape) (β S : ℝ) : Prop extends Equipped M β S where
  large₀ : 1024 ≤ S
  smallN : order β S ≤ degree β
  edges : (Fintype.card (Links M):ℝ) ≤ exp S
  wei : exp (-(S/8)) ≤ weight M β

lemma error (h : Fits M β S) (V W : Field M) :
    |std β (V*W⁻¹) - approx β (order β S) V W| ≤ exp (-(8*S)) := by
  have t (i : Links M) := local_bound h.pos.le S (V i*(W i)⁻¹)
  simp only [std,Pi.mul_apply,Pi.inv_apply,approx]
  rw [abs_of_nonneg (sub_nonneg.mpr (prod_le_prod
    (fun i _ => (t i).1) (fun i _ => (t i).2.1)))]
  refine (prod_error univ t).trans ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_right h.edges (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h.large₀]

lemma real_int (I : Laws M) (W : Field M) (β : ℝ) :
    Integrable (fun V => (std β (V*W⁻¹):ℂ)*I.a V) (prior M) := by
  have y : Continuous fun V => (std β (V*W⁻¹):ℂ) :=
    Complex.continuous_ofReal.comp ((cont_std β).comp (continuous_id.mul continuous_const))
  obtain ⟨C,t⟩ := isCompact_univ.exists_bound_of_continuousOn y.continuousOn
  exact I.ia.bdd_mul y.aestronglyMeasurable (Eventually.of_forall fun V => t V (Set.mem_univ _))

theorem applied_error (h : Fits M β S) (W : Field M) (I : Laws M) :
    ‖(∫ V, (std β (V*W⁻¹):ℂ)*I.a V ∂prior M) -
      (∫ V, (approx β (order β S) V W:ℂ)*I.a V ∂prior M)‖ ≤ exp (-(8*S))*I.mass := by
  have a := real_int I W β
  have b := combo_int I β (order β S) W
  rw [← integral_sub a b,Laws.mass,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (a.sub b).norm (I.ia.norm.const_mul _) fun V => ?_)
  simp only [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (error h V W) (norm_nonneg _)

#print axioms applied_error

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
