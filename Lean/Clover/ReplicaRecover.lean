import ReplicaGrid
/-!
# The overlap bound controls the terminal variation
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
theorem measured {J : Laws (fine l M)} (f : Equipped M β S) (p : 0 ≤ β)
    (e : TestAt (degree β) S (J.out (Cut.whole l M) p)) :
    (J.out (Cut.whole l M) p).mass ≤
      (2^order S-1) * (exp (S/4)*penalty S (J.out (Cut.whole l M) p)) +
      exp (2-3*S) * J.mass := by
  have b := zero_lt_one.trans_le ((show (1:ℝ) ≤ 20 by norm_num).trans f.large)
  have a := (tests b.le e f.outer f.inner).recover ((exp_pos _).trans_le f.inner)
    ((small (pow_pos f.pos 4) f.support).filter_mono (ae_mono (clip_le _ _ _))) (order S)
    (b:=exp (2-3*S)*J.mass) (by
      intro L hL t V
      have y := push_difference p (radius_pos M p b.le) J.ia L t V
      rw [hL] at y
      exact y.trans (mul_le_mul_of_nonneg_right (cost p b.le f.kernel)
        (integral_nonneg fun _ => norm_nonneg _)))
  let U := J.out (Cut.whole l M) p
  exact (integral_mono U.ia.norm (integrable_const _) a).trans_eq
    (by simp)


theorem absorb_tail {T L Z : ℝ} (hS : 20 ≤ S) (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    (hl : 0 ≤ L) (hL : L ≤ T / exp (4*S) + T)
    (he : T ≤ exp S * (Z+exp (-(8*S))*L)) :
    T ≤ exp (2*S) * Z := by
  have pos : 0 ≤ S := by linarith
  have a₁ := div_le_self hT (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 4*S))
  have a₂ : exp S * (exp (-(8*S))*L) ≤ (1/8)*(2*T) := by
    rw [← mul_assoc,Real.exp_neg,← div_eq_mul_inv]
    exact mul_le_mul (small_ratio (by linarith only [hS])) (by linarith only [a₁,hL])
      hl
      (by norm_num)
  have a₃ : 2*exp S ≤ exp (2*S) := by
    apply (le_div_iff₀ (exp_pos _)).mp
    rw [← Real.exp_sub]
    linarith only [Real.add_one_le_exp (2*S-S),hS]
  linarith only [he,hT,a₂,mul_le_mul_of_nonneg_right a₃ hZ]

#print axioms measured
#print axioms absorb_tail

end Replica

end Probe
end YMCS.Level.PureGuard

