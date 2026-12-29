import Vertices

/-!
Absolute convergence at one fixed cutoff from the single-edge estimates.
A site count is harmless here. The bound used for deletion remains local.
-/

namespace YMCS.CountableRows
open Vertices MeasureTheory Finset
noncomputable section

variable {ι α E R : Type*} [LinearOrder ι] [Fintype ι]

theorem rows {S : α → Finset ι} (support : ∀ a, (S a).Nonempty)
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) {C : ℝ}
    (row : ∀ (F : Finset α) i, (∑ a ∈ F with i ∈ S a, Real.exp (8*(S a).card)*w a) ≤ C) :
    Summable w := by
  classical
  apply summable_of_sum_le hw (c := Fintype.card ι * C)
  intro F
  calc
    _ ≤ ∑ a ∈ F, ∑ i : ι, if i ∈ S a then Real.exp (8*(S a).card)*w a else 0 := by
      apply sum_le_sum
      intro a _
      obtain ⟨i,hi⟩ := support a
      have h := mul_nonneg (Real.exp_pos (8*((S a).card:ℝ))).le (hw a)
      refine le_trans ?_ (single_le_sum
        (f := fun i => if i ∈ S a then Real.exp (8*(S a).card)*w a else 0)
        (fun i _ => by split <;> first | exact h | exact le_rfl) (mem_univ i))
      rw [if_pos hi]
      exact le_mul_of_one_le_left (hw a) (Real.one_le_exp (by positivity))
    _ ≤ ∑ _i : ι, C := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact row F i
    _ = _ := by simp

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedCommRing R] (V : Input ι α E R) (P : Parameters)

def Row : Prop := ∀ (F : Finset α) i,
    (∑ a ∈ F with i ∈ V.S a, Real.exp (8*(V.S a).card)*V.charge P a) ≤ P.C

omit [BorelSpace E] in
theorem absolute (row : Row V P) : Summable (V.charge P) := by
  refine rows (S := V.S) (fun a => ?_) (V.charge_nn P) row
  exact ⟨_,V.incl a ⟨0,V.count a⟩⟩

omit [BorelSpace E] [Fintype ι] [LinearOrder ι] in
theorem uniform (a : α) :
    P.t^V.p a * ‖V.coeff a‖ * (P.δ/P.t)^V.d a ≤ V.charge P a * (P.δ/P.t)^2 := by
  have c := P.hc
  have tp := P.tp
  have rp := P.rp
  have dp := tp.trans_le P.td
  have dr : P.δ ≤ P.r := by
    have h := (div_le_iff₀ rp).mp P.ball
    nlinarith [mul_le_mul_of_nonneg_right c dp.le]
  have B : 1 ≤ P.δ/P.t := (le_div_iff₀ tp).mpr (by simpa using P.td)
  have d : V.d a ≤ V.p a + 2 := by rcases V.extra a with h|h <;> omega
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B d) (by positivity)).trans ?_
  rw [pow_add,← mul_assoc, mul_comm (P.t^_),mul_assoc ‖V.coeff a‖,← mul_pow,
      mul_div_cancel₀ _ tp.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le dr _) (norm_nonneg _)) (by positivity)

def FamilyBound : Prop :=
  Summable (fun a => P.t^V.p a * ‖V.coeff a‖ * (P.δ/P.t)^V.d a)

omit [BorelSpace E] in
theorem fixed (row : Row V P) : FamilyBound V P := by
  have t := P.tp
  have d := t.trans_le P.td
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (uniform V P)
    ((absolute V P row).mul_right _)

variable [NormedAlgebra ℝ R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

omit [BorelSpace E] [LinearOrder ι] [Fintype ι] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] in
theorem terms [CompleteSpace R] (abs : FamilyBound V P) (X : ι → E) :
    Summable (V.term P X) := by
  have z := P.tp.trans_le P.td
  have d := P.tp
  apply Summable.of_norm_bounded abs
  intro a
  refine (V.term_bound P a X).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h (y : E) : Input.Q P y ≤ P.δ/P.t := by
    apply max_le ((le_div_iff₀ d).mpr (by simpa using P.td))
    unfold Input.clip
    split
    · assumption
    · rw [norm_zero]
      positivity
  simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s := univ) (f := fun j => Input.Q P (X (V.loc a j)))
    (g := fun _ => P.δ/P.t) (fun _ _ => zero_le_one.trans (le_max_left _ _))
    (fun _ _ => h _)

theorem full (abs : FamilyBound V P) (X : ι → E) :
    (V.family P abs).sum univ X = ∑' a, V.term P X a := by
  simp [Monomials.Data.sum,Input.family]

open scoped Ring
open NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormOneClass R]
  [NormedAlgebra ℚ R] [CompleteSpace R] [Countable α]

def high (μ : Measure E) (A : Finset ι) :=
  ∫ X, exp (∑' a, if V.S a ⊆ A then V.term P X a else 0) ∂Conditioned.product μ (P.δ/P.t)

theorem ratio (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (row : Row V P) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let I := high V P μ A
    let J := high V P μ (A.erase x)
    let z := I*J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
      ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ (P.t/P.u)^2 := by
  classical
  let D := V.family P (fixed V P row)
  let T := V.familyTest P (fixed V P row) row
  have same : ∀ y ∈ Metric.closedBall (0:E) (P.δ/P.t), D.Q y = max 1 ‖y‖ := by
    intro y hy
    change Input.Q P y = _
    rw [Input.Q,Input.clip,if_pos (by simpa [Metric.mem_closedBall] using hy)]
  have sym (y : E) : D.Q (-y) = D.Q y := by
    change Input.Q P (-y) = Input.Q P y
    rw [Input.Q,Input.Q,Input.clip_neg,norm_neg]
  have sz : T.C*T.u ≤ 1/1048576 := by
    change P.C * (P.u/P.r) ≤ _
    rw [← mul_div_assoc]
    exact P.tiny
  exact Conditioned.physical μ D (r := P.δ/P.t)
    (div_pos (P.tp.trans_le P.td) P.tp) dim same sym (V.term_odd P) T sz hx

end
end YMCS.CountableRows
