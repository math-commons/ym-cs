import GibbsTesting
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}


lemma normalize_pair {a b x y z e : ℝ} (p : 0 < a) (q : 0 < b)
    (xp : 0 ≤ x) (yp : 0 ≤ y) (hx : x ≤ a) (hy : y ≤ b)
    (u : exp (z-e)*b ≤ a) (v : exp (-z-e)*a ≤ b)
    (w : exp (z-e)*y ≤ x) (t : exp (-z-e)*x ≤ y) :
    |x/a-y/b| ≤ 2*e := by
  have f {a b x y m n : ℝ} (p : 0 < a) (q : 0 < b) (xp : 0 ≤ x) (hx : x ≤ a)
      (u : exp m*b ≤ a) (v : exp n*a ≤ b) (t : exp n*x ≤ y) :
      x/a-y/b ≤ -(n+m) := by
    have r := mul_le_mul_of_nonneg_right t p.le
    have g : exp (n+m)*(x/a) ≤ y/b := by
      rw [← mul_div_assoc,div_le_div_iff₀ p q,exp_add]
      linarith only [r,mul_le_mul_of_nonneg_left u
        (mul_nonneg (exp_pos n).le xp)]
    have h : exp (n+m) ≤ 1 := by
      apply le_of_mul_le_mul_right _ q
      rw [exp_add,one_mul]
      linarith only [v,mul_le_mul_of_nonneg_left u (exp_pos n).le]
    linarith only [g,Real.add_one_le_exp (n+m),mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr ((div_le_one p).mpr hx))]
  have g := f p q xp hx u v t
  have h := f q p yp hy v u w
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end YMCS.Gibbs
end
