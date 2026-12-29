import LoopMarkedTail

/-!
# Simultaneous high reflection kills all odd occurrence orders exactly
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


def reflect (u : α → ℂ) (a : α) := (-1:ℂ) ^ V.p a * u a

lemma power_reflect (u : α → ℂ) :
    power (reflect V u) m = (-1:ℂ) ^ highOrder V m * power u m := by
  simp only [power,reflect,highOrder,Finsupp.sum,Finsupp.prod,mul_pow,prod_mul_distrib,
    ← pow_mul,prod_pow_eq_pow_sum]

lemma sign_term (X : ι → E) (a : α) :
    V.term P (-X) a = (-1:ℂ) ^ V.p a * V.term P X a := by
  have sign : (-1:ℝ) ^ V.d a = (-1:ℝ) ^ V.p a := by
    rcases V.extra a with h|h
    · rw [h]
    rw [h,pow_add]
    norm_num
  simp only [Input.term,Pi.neg_apply,Input.clip_neg,V.odd,prod_neg,card_univ,
    Fintype.card_fin,sign,Complex.real_smul]
  push_cast
  ring

variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)


omit [Countable α] in
theorem reflected_mass (A : Finset ι) (u : α → ℂ) :
    actual V P μ A (reflect V u) = actual V P μ A u := by
  have f := YMCS.Conditioned.flip (ι:=ι) μ (cap_pos P)
  unfold actual
  refine Eq.trans ?_ (f.integral_comp measurableEmbedding_neg _)
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  apply congrArg Complex.exp
  apply tsum_congr
  intro a
  simp only [sign_term,reflect]
  split
  · ring
  rfl

include dim row hx in
theorem coeff_odd (slack : P.t < P.u) (odd : Odd (highOrder V m)) :
    coeff V P μ B x m = 0 := by
  obtain ⟨a,_,b⟩ := coefficients V P μ dim row slack hx
  let c := coeff V P μ B x
  let d := fun i => (-1:ℂ) ^ highOrder V i * c i
  have z : YMCS.Isolation.Vanishes (fun i => d i - c i) := by
    intro u hu
    have h : ∀ i, ‖u i‖ ≤ 1 := fun i => (hu i).le
    have q : ∀ i, ‖reflect V u i‖ ≤ 1 := by intro i; simp [reflect,hu]
    have p := (b _ q).2.2
    simp only [power_reflect,reflected_mass] at p
    simpa only [mul_sub,sub_self,d,c,mul_comm,mul_left_comm,mul_assoc] using (p.sub (b u h).2.2)
  have y : Summable (fun i => ‖d i‖) := by simpa [d,c] using a
  have h : Summable (fun i => ‖d i - c i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _) (y.add a)
  have e := YMCS.Isolation.unique z h m
  simp only [d,c,odd.neg_one_pow,neg_one_mul] at e
  linear_combination -e/2

#print axioms power_reflect
#print axioms sign_term
#print axioms reflected_mass
#print axioms coeff_odd
end YMCS.Torus.WilsonLoop.Marked.High
