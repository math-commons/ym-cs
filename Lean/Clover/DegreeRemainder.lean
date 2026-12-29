import DegreeLower
/-!
# An exponential tail for a positive Taylor series at linear degree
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

def polynomial (N : ℕ) (x : ℝ) := ∑ i ∈ Finset.range (N+1), x^i / i.factorial

lemma poly_low (N : ℕ) (h : 0 ≤ x₁) : 0 ≤ polynomial N x₁ :=
  sum_nonneg fun _ _ => by positivity

lemma poly_high (N : ℕ) (h : 0 ≤ x₁) : polynomial N x₁ ≤ exp x₁ :=
  sum_le_hasSum _ (fun _ _ => by positivity) (series _)

theorem tail (h : 0 ≤ x₁) (a : x₁ * exp 1 + 10*S ≤ N) :
    exp x₁ - polynomial N x₁ ≤ exp (-(10*S)) := by
  have z := (hasSum_nat_add_iff' (N+1)).mpr (series x₁)
  have d := ((hasSum_nat_add_iff' (N+1)).mpr (series (x₁*exp 1))).mul_left
    (exp (-(N:ℝ)))
  refine le_trans (hasSum_le (fun i => ?_) z d) ?_
  · simp only [mul_pow,← Real.exp_nat_mul]
    have q : 1 ≤ exp (-(N:ℝ)) * exp (((i+(N+1):ℕ):ℝ)*1) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      push_cast
      linarith
    rw [← mul_div_assoc,mul_left_comm]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) q) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (poly_low N (by positivity : 0 ≤ x₁*exp 1))) (exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [a]

#print axioms tail

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

