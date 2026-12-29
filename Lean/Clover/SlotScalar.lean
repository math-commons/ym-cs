import SlotUniform
/-!
# One-sided scalar changes at large energy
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

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

lemma inflate {a b d : ℝ} (p : 0 ≤ S) (ha : 0 ≤ a) (v : a ≤ b+d) :
    a^2 ≤ (1+exp (-(S/16)))*b^2 + 2*exp (S/16)*d^2 := by
  have r : 1 ≤ exp (S/16) := Real.one_le_exp_iff.mpr (by positivity)
  have y : 2*b*d ≤ exp (S/16)*d^2 + exp (-(S/16))*b^2 := by
    apply le_of_mul_le_mul_left _ (exp_pos (S/16))
    rw [mul_add (exp (S/16)),← mul_assoc (exp (S/16)) (exp (-(S/16))),
      ← exp_add,add_neg_cancel,Real.exp_zero]
    nlinarith only [sq_nonneg (b-exp (S/16)*d)]
  nlinarith only [pow_le_pow_left₀ ha v 2,y,mul_le_mul_of_nonneg_right r (sq_nonneg d)]

theorem sum_bound {U : Field L → Field M} {Z : ℝ} (s : 0 ≤ S)
    (d : Small M N S) (J : Laws L) (e : Measurable T) (f : Measurable U)
    (a : ∀ p : Index M N, ‖value T J p‖ ≤ ‖value U J p‖ + exp (S/32)*Z) :
    Signal.cost N T J ≤ (1+exp (-(S/16)))*Signal.cost N U J + 2*exp (9*S/64)*Z^2 := by
  rw [costs e,costs f]
  refine (sum_le_sum fun p _ => inflate s (norm_nonneg _) (a p)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right d.wordCount (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show 9*S/64 = S/64 + (S/16 + 2*(S/32)) by ring,exp_add,exp_add]
  ring

#print axioms sum_bound

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

