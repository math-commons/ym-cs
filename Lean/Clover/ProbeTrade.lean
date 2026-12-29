import ProbeAllowance
/-!
# Eliminate the high difference tail against the cap variation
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

lemma error_part (hS : 20 ≤ S) : exp (2-3*S)*(4*exp (S/2)) ≤ 1/8 := by
  rw [mul_left_comm,← Real.exp_add, show 2-3*S+S/2 = -(3*S-S/2-2) by ring, Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [hS,Real.add_one_le_exp (3*S-S/2-2)]

lemma small_ratio {a b : ℝ} (u : a+8 ≤ b) : exp a / exp b ≤ 1/8 := by
  rw [← Real.exp_sub, show a-b = -(b-a) by ring,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8)
    (by linarith only [Real.add_one_le_exp (b-a),u])

lemma trade {T W L Y Z : ℝ} (hS : 20 ≤ S) (hT : 0 ≤ T)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (w : W ≤ 4*exp (S/2)*T)
    (e : L ≤ (2^order S-1) * (exp (S/4) * Y) +
      exp (2-3*S) * W)
    (u : T ≤ L + T / exp (4*S)) (v : Y ≤ Z + T / exp (4*S)) :
    T ≤ exp S * Z := by
  have hs : 0 ≤ S := by linarith
  let a := S/2+1+S/4
  have ha : a+3 ≤ S := by unfold a; linarith
  have g : (2^order S-1) * (exp (S/4)*Y) ≤ exp a * Y := by
    rw [← mul_assoc,show a = S/2+1+S/4 by rfl, Real.exp_add _ (S/4)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gain hs) (exp_pos _).le) hY
  have ee : exp (2-3*S)*W ≤ (1/8)*T := by
    refine (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (error_part hS) hT
  have h1 : T / exp (4*S) ≤ (1/8)*T := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa using small_ratio (a:=0) (b:=4*S) (by linarith)) hT
  have h2 : exp a * Y ≤ exp a * Z + (1/8)*T := by
    refine (mul_le_mul_of_nonneg_left v (exp_pos _).le).trans ?_
    rw [mul_add, mul_div_assoc',mul_div_right_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (small_ratio (by linarith)) hT)
  have h3 : 4 * exp a ≤ exp S := by
    apply (le_div_iff₀ (exp_pos _)).mp
    rw [← Real.exp_sub]
    linarith only [ha,Real.add_one_le_exp (S-a)]
  linarith only [hT,h2,h1,e,ee,u,g,mul_le_mul_of_nonneg_right h3 hZ]

#print axioms trade

end Probe
end YMCS.Level.PureGuard

