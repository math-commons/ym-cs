import QuadraticSource

/-!
# A common deletion estimate for the two kinds of high vertices

h = u/r and k = u/r_* are the two radius ratios. The source disk has
normalized radius b = |λ|/r_*². At the first allowed source degree
the factor k^(d-2) is exactly one.
-/

namespace YMCS.Thermal
open Finset MeasureTheory Real Monomials Majorant QuadraticSource
noncomputable section

variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
  [MeasurableSpace R] [NormedCommRing R] (D : Data ι α E R)

structure Mix where
  h : ℝ
  k : ℝ
  b : ℝ
  C : ℝ
  hh : 0 ≤ h
  hk : 0 ≤ k
  hb : 0 ≤ b
  hc : 1 ≤ C
  cap : C*h*D.B + b ≤ 1/4
  reg : h*D.B ≤ 1
  src : k*D.B ≤ 1
  small : C*h+b ≤ 1/524288
  lower : ∀ x, 1 ≤ D.Q x
  unit : D.s = 1
  p : α → ℕ
  weights : α → ℝ
  sources : α → ℝ
  nn : ∀ a, 0 ≤ weights a
  pos : ∀ a, 0 ≤ sources a
  terms : ∀ a,
    ((1 ≤ p a ∧ D.d a ≤ p a + 2) ∧ D.C a ≤ weights a*h^(p a)) ∨
    ((2 ≤ D.d a) ∧ D.C a ≤ sources a*b*k^(D.d a-2))
  row : ∀ (F : Finset α) (i : ι),
    (∑ a ∈ F with i ∈ D.S a, exp (8*(D.S a).card)*weights a) ≤ C
  second : ∀ (F : Finset α) (i : ι),
    (∑ a ∈ F with i ∈ D.S a, exp (8*(D.S a).card)*sources a) ≤ 1

theorem intrinsic {u r w c : ℝ} (hu : 0 < u) (hr : 0 < r)
    {d : ℕ} (hd : 2 ≤ d) :
    w / u^2 * c * u^d = (c*r^d)*(w/r^2)*(u/r)^(d-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left,pow_add,pow_add,div_pow]
  field_simp

variable {D} (T : Mix D)
include T in
lemma letter {q : ℝ} (h : 1 ≤ q) (hq : q ≤ D.B) (a : α) :
    unitCost D q a ≤ T.weights a*(T.h*q^3)+T.sources a*(T.b*q^2) := by
  have hq0 := zero_le_one.trans h
  have ht := T.hh
  have hb := T.hb
  have hw := T.nn a
  have hs := T.pos a
  rcases T.terms a with ⟨⟨hj,hd⟩,hm⟩ | ⟨hd,hm⟩
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have cap := (mul_le_mul_of_nonneg_left hq ht).trans T.reg
    refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hq0 _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((scaled h ht cap hd hj).trans_eq (by ring)) hw
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have cap := (mul_le_mul_of_nonneg_left hq T.hk).trans T.src
    refine (mul_le_mul_of_nonneg_right hm (pow_nonneg hq0 _)).trans ?_
    have split : q^(D.d a) = q^(D.d a-2) * q^2 := by
      rw [← pow_add,Nat.sub_add_cancel hd]
    rw [split,← mul_assoc,mul_assoc (T.sources a*T.b),← mul_pow]
    have ht' := pow_le_one₀ (mul_nonneg T.hk hq0) cap (n := D.d a-2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) ht') (sq_nonneg _)

def test : Row D where
  A := T.C*T.h
  B := T.b
  hA := mul_nonneg (zero_le_one.trans T.hc) T.hh
  hB := T.hb
  unit := T.unit
  small := T.small
  top := T.cap
  lower := T.lower
  sum := by
    intro F i q hq h
    have ht := T.hh
    have hb := T.hb
    have hp := zero_le_one.trans hq
    refine (sum_le_sum (s := F.filter (fun a => i ∈ D.S a)) fun a _ =>
      mul_le_mul_of_nonneg_left (letter T hq h a)
        (exp_pos (8*(D.S a).card)).le).trans ?_
    simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul]
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (T.row F i) ht) (pow_nonneg hp 3)
    have b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (T.second F i) hb) (pow_nonneg hp 2)
    exact add_le_add a (by simpa only [one_mul] using b)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [Fintype ι] [DecidableEq α] [Countable α]
  [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [BorelSpace R]
  [SecondCountableTopology R] [NormOneClass R] [CompleteSpace R]

open scoped Ring
include T in
theorem ratio (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ Metric.closedBall (0:E) r, D.Q x = max 1 ‖x‖)
    {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂Conditioned.product μ r
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂Conditioned.product μ r
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ 1 := by
  letI := Conditioned.prob μ hr
  letI : IsProbabilityMeasure (Conditioned.product (ι := ι) μ r) := by
    unfold Conditioned.product; infer_instance
  have ind : Owner.Lists.Independent (Conditioned.product (ι := ι) μ r) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => Conditioned.law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  exact QuadraticSource.ratio (test T) (ν := Conditioned.law μ r)
    (fun i => (measurePreserving_eval (fun _ : ι => Conditioned.law μ r) i).map_eq)
    ind 0 (Conditioned.bell_integrable D) (Conditioned.moment μ D hr dim same) hx

end
end YMCS.Thermal
namespace YMCS.SourceArrays

open YMCS MeasureTheory Coefficients Counters ArrayLog NormedSpace
open scoped Ring Classical
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace
variable {ι α E K : Type*} [LinearOrder ι] [Fintype ι] [Countable α]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K] [DecidableEq K]
  {d : ℕ} [Weight (K → Counter d)]

theorem coefficients
    (D : Monomials.Data ι α E (AddMonoidAlgebra ℂ (K → Counter d)))
    (T : Thermal.Mix D)
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ Metric.closedBall (0:E) r, D.Q x = max 1 ‖x‖)
    {A : Finset ι} {x : ι} (hx : x ∈ A)
    (F : Finset (K → ℕ)) (capacity : ∀ m ∈ F, ∀ i, m i < d) :
    let I := ∫ X, exp (D.sum A X) ∂Conditioned.product μ r
    let J := ∫ X, exp (D.sum (A.erase x) X) ∂Conditioned.product μ r
    let z := I*J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      ∑ m ∈ F, Weight.w (record d m) * ‖(series z).coeff (record d m)‖ ≤ 1 := by
  obtain ⟨a,b,c,e⟩ := Thermal.ratio T μ hr dim same hx
  exact ⟨a,b,(selected F capacity _).trans (absolute c e)⟩

end YMCS.SourceArrays
