import LoopMarkedSingleCoeff

/-!
# A product bound for every multiset, including zero coefficient letters
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (n : ℕ) (d : α → ℝ) (hd : ∀ a, 0 < d a) (bd : ∀ a, ‖V.coeff a‖ ≤ d a)
    (hn : 0 < n)

lemma amount_scale (L : ℝ) :
    amount (fun i => L^(V.p i) * d i) m =
      L^(highOrder V m) * amount d m := by
  simp only [amount,Finsupp.prod,highOrder,Finsupp.sum,mul_pow,← pow_mul,
    prod_mul_distrib,prod_pow_eq_pow_sum]

lemma prices_inverse (h : highOrder V m = n) :
    (amount (prices V P n d) m)⁻¹ =
      (budget n * P.t / P.r)^n * amount (fun a => d a * P.r^V.p a) m := by
  have e : (amount (prices V P n d) m)⁻¹ =
      amount (fun i => (budget n * P.t)^V.p i * d i) m := by
    simp only [amount,Finsupp.prod,prices,inv_pow,prod_inv_distrib,inv_inv]
  rw [e,amount_scale,h]
  have y : (fun a => d a * P.r^V.p a) = (fun a => P.r^V.p a * d a) := by
    funext a; exact mul_comm _ _
  rw [y,amount_scale,h,← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ P.rp.ne')]

lemma prices_cont : Continuous (fun z : ℝ => amount (fun a => (‖V.coeff a‖+z) * P.r^V.p a) m) := by
  unfold amount Finsupp.prod
  fun_prop

variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)

include dim row hn hx
theorem charge_product (h : highOrder V m = n) :
    ‖coeff V P μ B x m‖ ≤ (budget n * P.t / P.r)^n * amount (V.charge P) m := by
  let f (z : ℝ) (a : α) := ‖V.coeff a‖+z
  have k : Tendsto (fun z : ℝ => (budget n * P.t / P.r)^n *
        amount (fun a => f z a * P.r^V.p a) m)
      (𝓝[>] 0) (𝓝 ((budget n * P.t / P.r)^n * amount (V.charge P) m)) := by
    have e : (fun a => f 0 a * P.r^V.p a) = V.charge P := by funext a; simp [f,Input.charge]
    rw [← e]
    exact tendsto_const_nhds.mul ((prices_cont V P m).continuousAt.continuousWithinAt)
  apply ge_of_tendsto k
  filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
  have h₁ (i : α) : 0 < f z i := add_pos_of_nonneg_of_pos (norm_nonneg _) hz
  have h₂ (i : α) : ‖V.coeff i‖ ≤ f z i := le_add_of_nonneg_right hz.le
  have hp : 0 < amount (prices V P n (f z)) m :=
    prod_pos fun i _ => pow_pos (prices_pos V P n _ h₁ hn i) _
  rw [← prices_inverse V P m n (f z) h,← one_div,le_div_iff₀ hp,mul_comm]
  exact single_coeff V P m n (f z) h₁ h₂ hn μ dim row hx h

#print axioms amount_scale
#print axioms prices_inverse
#print axioms charge_product
end YMCS.Torus.WilsonLoop.Marked.High
