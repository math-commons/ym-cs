import SlotScalar
/-!
# The dissipative estimate absorbs scalar errors at a peak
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

theorem absorb {x y b C Z : ℝ} (s : 1024 ≤ S) (p : 0 ≤ C) (u : C ≤ exp (S/32))
    (v : 0 ≤ x) (h : b ≤ x)
    (a : x ≤ Z^2+C*(y-x)) (t : y ≤ (1+exp (-(S/16)))*b + 2*exp (9*S/64)*Z^2) :
    x ≤ exp (S/4)*Z^2 := by
  have m : y-x ≤ exp (-(S/16))*x + 2*exp (9*S/64)*Z^2 := by
    linarith only [t,h,mul_le_mul_of_nonneg_left h (exp_pos (-(S/16))).le]
  have z := (mul_le_mul_of_nonneg_left m p).trans
    (mul_le_mul_of_nonneg_right u (by positivity))
  rw [mul_add,← mul_assoc,← exp_add] at z
  have d : exp (S/32 + -(S/16)) ≤ 1/2 := by
    rw [show S/32 + -(S/16)= -(S/32) by ring,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (S/32),s])
  have e : 2 + 4*exp (11*S/64) ≤ exp (S/4) := by
    have r : 1 ≤ exp (11*S/64) := Real.one_le_exp_iff.mpr (by linarith only [s])
    have f : 6 ≤ exp (5*S/64) := by linarith only [Real.add_one_le_exp (5*S/64),s]
    rw [show S/4= 5*S/64 + 11*S/64 by ring,exp_add]
    linarith only [r,mul_le_mul_of_nonneg_right f (exp_pos (11*S/64)).le]
  rw [show 11*S/64=S/32 + 9*S/64 by ring,exp_add] at e
  linarith only [a,z,mul_le_mul_of_nonneg_right d v,mul_le_mul_of_nonneg_right e (sq_nonneg Z)]

#print axioms absorb

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

