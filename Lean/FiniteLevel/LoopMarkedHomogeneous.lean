import LoopMarkedConnected

/-!
# A volume-independent polynomial price on every homogeneous layer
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

variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)


def jetFee (P : Parameters) := Real.exp 1 * 4194304 * 16^3 * P.C / P.r

lemma jetFee_pos : 0 < jetFee P := by
  have := P.rp
  have := zero_lt_one.trans_le P.hc
  unfold jetFee
  positivity

lemma combine {n : ℕ} (hn : 0 < n) :
    (budget n * P.t / P.r)^n * (Real.exp 1 * ((n:ℝ)*P.C)^n) ≤
      (jetFee P * P.t * (n:ℝ)^10)^n := by
  have := P.rp
  have := zero_lt_one.trans_le P.hc
  have := P.tp
  have a : 0 ≤ budget n := by unfold budget duty siteScale; positivity
  have b : Real.exp 1 ≤ Real.exp 1 ^ n := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) (show 1 ≤ n from hn)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (by positivity))
    (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  unfold budget duty siteScale jetFee
  congr 1
  ring

include dim row hx in
theorem homogeneous (slack : P.t < P.u) {n : ℕ} (hn : 0 < n) (M : Finset (α →₀ ℕ))
    (h : ∀ m ∈ M, highOrder V m = n) :
    (∑ m ∈ M, ‖coeff V P μ B x m‖) ≤ (jetFee P * P.t * (n:ℝ)^10)^n := by
  let T := M.filter fun i => coeff V P μ B x i ≠ 0
  have t : ∀ m ∈ T, highOrder V m = n := fun i hi => h i (mem_filter.mp hi).1
  have s : ∀ m ∈ T, YMCS.Activities.Reached V.S m.support {x} :=
    fun _ hi => YMCS.FinitePatch.reached V P μ dim row slack hx (mem_filter.mp hi).2
  have u : ∑ m ∈ M, ‖coeff V P μ B x m‖ = ∑ m ∈ T, ‖coeff V P μ B x m‖ := by
    symm
    refine sum_subset (filter_subset _ M) (fun i hi q => ?_)
    rw [norm_eq_zero]
    exact by_contra fun neq => q (mem_filter.mpr ⟨hi,neq⟩)
  have z := connected_sum V P {x} T row hn n le_rfl t s
  have ne : (n:ℝ) ≠ 0 := by positivity
  simp only [allowance,card_singleton,Nat.cast_one,one_mul,div_self ne] at z
  have a : 0 ≤ budget n * P.t / P.r := by
    have := P.tp
    have := P.rp
    unfold budget duty siteScale
    positivity
  rw [u]
  refine le_trans ?_ (combine P hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (pow_nonneg a n))
  rw [mul_sum]
  exact sum_le_sum fun i hi => charge_product V P i n hn μ dim row hx (t i hi)

include dim row hx in
theorem layer_bound (slack : P.t < P.u) {n : ℕ} (hn : 0 < n) :
    layer (highOrder V) (coeff V P μ B x) n ≤ (jetFee P * P.t * (n:ℝ)^10)^n := by
  refine Real.tsum_le_of_sum_le (fun i => norm_nonneg _) ?_
  intro J
  let f : {m // highOrder V m = n} → α →₀ ℕ := Subtype.val
  have w : ∀ m ∈ J.image f, highOrder V m = n := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact k.property
  have b := homogeneous V P μ dim row hx slack hn _ w
  rw [sum_image (show Set.InjOn f ↑J from Subtype.val_injective.injOn)] at b
  exact b

#print axioms jetFee_pos
#print axioms combine
#print axioms homogeneous
#print axioms layer_bound
end YMCS.Torus.WilsonLoop.Marked.High
