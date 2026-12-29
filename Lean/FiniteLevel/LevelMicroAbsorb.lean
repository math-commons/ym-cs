import LevelMicroRepeat
/-!
# Block gauge payment with a level-dependent energy coefficient only
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Micro
open Matrix Colour YMCS.Torus.WilsonFree Forest.WilsonBall
open YMCS.Ward.Path YMCS.LatticePaths YMCS.AbsoluteSeries YMCS.Evaluation YMCS.SpatialCost
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B C : Matrix ι ι ℂ} {K D r b δ ε t η ρ β : ℝ} {a : ι → ℝ}
  {M : Shape} {U V : Field M} {x y o : Site M} {i j : Axis} {k m n : ℕ}
open ScoreRows.Propagation.VacuumDensity
variable {N : ℕ} [NeZero N] {z : ZMod N}
def energyFee (K : ℝ) (m : ℕ) := 3 * (K*coeff m)^2 * (choices m * Mixed.volume 1 * 4)

lemma young (t : ℝ) (hb : 0 ≤ b) : t * √b ≤ 1 + t^2*b := by
  rw [← Real.sq_sqrt hb]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  nlinarith only [sq_nonneg (t * √b - 1/2)]

theorem absorb (hK : 0 ≤ K) (hm : 0 < m) (big : 12*K ≤ m)
    (wide : ∀ i, 4*(m+1) ≤ (M i).val) (U : Field M) :
    K * length (rotate (blocks m U) U) ≤ 4*Forest.count M + energyFee K m * energy U := by
  let p (x : Site M) := Tent.charge U (corner m x) 1
  have one (x : Site M) (i : Axis) :
      K * op.d ((rotate (blocks m U) U) (x,i)) 1 ≤
        2*K*(cut m (x i):ℝ) + (1+(K*coeff m)^2*p x) := by
    have h := mul_le_mul_of_nonneg_left (block_price hm wide U x i) hK
    have g := young (K*coeff m) (show 0 ≤ p x from Tent.charge_nn ..)
    unfold p at *
    linarith only [h,g]
  have e := sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun i _ => one x i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at e
  have hi := all_cut (M:=M) hm (fun i => by have := wide i; omega)
  have b₁ := mul_le_mul_of_nonneg_right big
    (show 0 ≤ ∑ x : Site M, ∑ i, (cut m (x i):ℝ) by positivity)
  have h₀ := mul_le_mul_of_nonneg_left (charge_bound hm U)
    (sq_nonneg (K * coeff m))
  refine e.trans ?_
  unfold p energyFee
  rw [show Fintype.card Axis = 3 by simp [Axis]]
  push_cast
  unfold Forest.count at *
  linarith only [hi,b₁,h₀]

#print axioms absorb

end Micro

end YMCS.Level.PureGuard
