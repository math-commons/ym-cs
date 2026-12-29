import DegreeSquare
/-!
# A stronger terminal ratio after recovery through the quadratic pairing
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

lemma divide_square {L T H A : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hs : 1024 ≤ S) (hl : T ≤ L + T/exp (4*S))
    (hm : H ≤ 4*exp (S/2)*T)
    (f : L^2 ≤ exp (3*S/8)*A*H) :
    T ≤ exp S/2*A := by
  have b : 2 ≤ exp (4*S) := by linarith only [Real.add_one_le_exp (4*S),hs]
  have a := div_le_div_of_nonneg_left hT (by norm_num : (0:ℝ)<2) b
  have v : T/2 ≤ L := by linarith only [hl,a]
  have u : T^2 ≤ 16*exp (7*S/8)*A*T := by
    have g := f.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (exp_pos _).le hA))
    rw [show 7*S/8 = 3*S/8+S/2 by ring,Real.exp_add]
    nlinarith only [g,pow_le_pow_left₀ (by positivity) v 2]
  have d : 32*exp (7*S/8) ≤ exp S := by
    apply (le_div_iff₀ (exp_pos _)).mp
    rw [← Real.exp_sub]
    linarith only [Real.add_one_le_exp (S-7*S/8),hs]
  rcases hT.eq_or_lt with e|p
  · rw [← e]; positivity
  apply le_of_mul_le_mul_right _ p
  rw [← sq]
  exact u.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [d]) hA) hT)

lemma close {T L Z A : ℝ} (hs : 1024 ≤ S) (hT : 0 ≤ T)
    (hu : L ≤ T/exp (4*S)+T)
    (y : A ≤ Z+exp (-(8*S))*L+T/exp (4*S))
    (h : T ≤ exp S/2*A) : T ≤ exp S*Z := by
  have ps : 0 ≤ S := by linarith
  have a₁ := div_le_self hT (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 4*S))
  have a : exp S*(exp (-(8*S))*L) ≤ (1/8)*(2*T) := by
    rw [← mul_assoc,← exp_add]
    have b : exp (S + -(8*S)) ≤ 1/8 := by
      rw [show S + -(8*S) = -(7*S) by ring,Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (7*S),hs])
    exact (mul_le_mul_of_nonneg_left (by linarith only [a₁,hu] : L ≤ 2*T)
      (exp_pos _).le).trans (mul_le_mul_of_nonneg_right b (by positivity))
  have b : exp S*(T/exp (4*S)) ≤ T/8 := by
    rw [← mul_div_assoc,mul_comm (exp S),mul_div_assoc,← exp_sub,div_eq_mul_one_div]
    have z : exp (S-4*S) ≤ 1/8 := by
      rw [show S-4*S = -(3*S) by ring,Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (3*S),hs])
    exact mul_le_mul_of_nonneg_left z hT
  linarith only [h,a,b,hT,mul_le_mul_of_nonneg_left y (exp_pos S).le]

#print axioms divide_square
#print axioms close

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

