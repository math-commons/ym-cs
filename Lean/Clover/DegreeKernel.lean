import DegreeCompare
/-!
# Uniform control after one more convolution by the last kernel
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

lemma raw (h : Fits M β S) (e : TestAt (order β S) S I) (W : Field M) :
    ‖∫ V, (std β (V*W⁻¹):ℂ)*I.a V ∂prior M‖ ≤ exp (S/4)*penalty S I := by
  have q := read_bound h.toEquipped h.smallN e W
  have r := applied_error h W I
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add r q).trans ?_)
  rw [penalty,mul_add,add_comm]
  refine add_le_add le_rfl (le_mul_of_one_le_left ?_ ?_)
  · rw [← density_mass]; positivity
  exact Real.one_le_exp_iff.mpr (by linarith only [h.large₀])

lemma convolved (h : Fits M β S) (e : TestAt (order β S) S I)
    (U : Field (fine l M)) :
    ‖∫ V, ((Cut.whole l M).K β U V:ℂ)*I.a V ∂prior M‖ ≤ exp (3*S/8)*penalty S I := by
  let W := Vacuum.predict l M U
  have u (V : Field M) : ((Cut.whole l M).K β U V:ℂ)*I.a V =
      ((std β (V*W⁻¹):ℂ)*I.a V)/(weight M β:ℂ) := by
    simp only [Cut.K,Cut.whole,mul_one,Slice.kernel,Complex.ofReal_div,div_mul_eq_mul_div]
    rfl
  simp only [u,integral_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le]
  rw [div_le_iff₀ (weight_pos _ _)]
  refine (raw h e W).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h.wei
      (mul_nonneg (exp_pos _).le (penalty_nn _ _))))
  rw [mul_right_comm,← exp_add,show 3*S/8 + -(S/8) = S/4 by ring]

#print axioms convolved

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

