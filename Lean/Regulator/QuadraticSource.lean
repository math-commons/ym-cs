import Vertices

/-!
# A source with quadratic onset at fixed displacement

For these estimates no power of the displacement is extracted from
the log. Sum both kinds of vertices at a common coordinate size q
before integrating the rooted list bound.
-/

namespace YMCS.QuadraticSource
open Finset Real MeasureTheory ProbabilityTheory Monomials Majorant CountWords OrderedExp
noncomputable section

lemma factorial {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    (∑ n ∈ range m, ((n : ℝ)+1)*z^(n+1)*((↑(n+1).factorial : ℝ)⁻¹))
       ≤ z * exp z := by
  have eq (n : ℕ) : ((n : ℝ)+1)*z^(n+1)*((↑(n+1).factorial : ℝ)⁻¹) =
      z * (z^n / (n.factorial : ℝ)) := by
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
  simp_rw [eq,← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz m) hz

variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
  [MeasurableSpace R] [NormedCommRing R] (D : Data ι α E R)

def unitCost (q : ℝ) (a : α) := D.C a*q^(D.d a)
def v (q : ℝ) (a : α) := 4^(D.S a).card * unitCost D q a

structure Row where
  A : ℝ
  B : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  unit : D.s = 1
  small : A+B ≤ 1/524288
  top : A*D.B+B ≤ 1/4
  lower : ∀ x, 1 ≤ D.Q x
  sum : ∀ (F : Finset α) (x : ι) (q : ℝ), 1 ≤ q → q ≤ D.B →
    (∑ a ∈ F with x ∈ D.S a, exp (8*(D.S a).card)*unitCost D q a) ≤ A*q^3+B*q^2

omit [LinearOrder ι] in
lemma unit_nn (x : E) (a : α) : 0 ≤ unitCost D (D.Q x) a :=
  mul_nonneg (D.Cnn a) (pow_nonneg (D.Qnn _) _)

variable {D} (T : Row D)
include T in
lemma size (x : E) :
    T.A*D.Q x^3 + T.B*D.Q x^2 ≤ D.Q x^2 / 4 := by
  have h := (add_le_add_left (mul_le_mul_of_nonneg_left (D.top x) T.hA) T.B).trans T.top
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (D.Q x))]

include T in
lemma bound (x : E) (k : ι × Word α) :
    D.envelope k.1 k.2 x * (∏ j, (4:ℝ)^(D.S (k.2.2 j)).card)
       ≤ ListRow.mass (v D (D.Q x)) (letters k) * ((↑(k.2.1+1).factorial : ℝ)⁻¹) := by
  have h : D.gain k.2 = 1 := by simp [Data.gain,T.unit]
  rw [Data.envelope,h,div_one,Data.raw,mass_eq,mul_comm _ ((↑(k.2.1+1).factorial : ℝ)⁻¹),
    mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine prod_le_prod (fun _ _ => mul_nonneg (D.factor_nn _ _ (D.Qnn _)) (by positivity)) ?_
  intro j _
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Data.factor
  split
  · exact le_rfl
  · exact unit_nn _ _ _

variable [NormedAlgebra ℝ R] [BorelSpace R] [SecondCountableTopology R]
    [Countable ι] [NormOneClass R]

include T in
lemma price (k : ι × Word α) (x : E) {root : ι} (hk : ok D.S root k) :
    cost D x k ≤ ListRow.mass (v D (D.Q x)) (letters k)*((↑(k.2.1+1).factorial : ℝ)⁻¹) := by
  have he : k.1 ∈ univ.biUnion (fun j => D.S (k.2.2 j)) :=
    mem_biUnion.mpr ⟨0,mem_univ _,hk.1 _ (List.mem_ofFn.mpr ⟨0,rfl⟩)⟩
  have subset : D.lists.S k = univ.biUnion (fun j => D.S (k.2.2 j)) :=
    insert_eq_of_mem he
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (D.env_nn _ _ _)) (bound T x k)
  rw [prod_pow_eq_pow_sum,subset]
  exact pow_le_pow_right₀ (by norm_num) card_biUnion_le

variable [DecidableEq α]

include T in
lemma pointwise (L : Finset (ι × Word α)) (i : ι) (x : E) :
    ∑ k ∈ L with i ∈ D.lists.S k, cost D x k ≤ (T.A+T.B)*bell D x := by
  let z := T.A*D.Q x^3 + T.B*D.Q x^2
  have hz : 0 ≤ z := by
    have := T.hA
    have := T.hB
    have := D.Qnn x
    unfold z
    positivity
  have h (F : Finset α) (e : ι) := T.sum F e _ (T.lower x) (D.top x)
  have hn (a : α) : 0 ≤ v D (D.Q x) a :=
    mul_nonneg (by positivity) (unit_nn _ _ _)
  refine le_trans (b := z * exp z) ?_
    (Triple.source_point (T.lower x) T.hA T.hB le_rfl (size T x))
  refine dominate _ D.S i hn hz ?_ ?_ _ (fun n => (↑(n+1).factorial : ℝ)⁻¹)
    (by intro n; positivity) (fun k _ hok => price T k x hok)
    (fun k hk bad => cost_zero k x (mem_filter.mp hk).2 bad) (factorial hz)
  · intro F e
    refine le_trans (sum_le_sum fun a _ => ?_) (h F e)
    exact mul_le_mul_of_nonneg_right (Vertices.Input.card_weight _).2 (unit_nn _ _ _)
  · intro F
    refine le_trans (sum_le_sum fun a _ => ?_) (h F i)
    rw [v,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Vertices.Input.card_weight _).1 (unit_nn _ _ _)

variable {μ : Measure (ι → E)} {ν : Measure E} [IsProbabilityMeasure ν]

include T in
theorem rows (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ib : Integrable (bell D) ν) (moment : ∫ x, bell D x ∂ν ≤ 24576) : D.Rows μ := by
  intro L root
  let P := L.filter (fun k => root ∈ D.lists.S k)
  simp_rw [marginal (D := D) marg]
  rw [← integral_finsetSum P (f := fun k x => cost D x k) (fun k _ => cost_int k)]
  have h := integral_mono
    (integrable_finsetSum P (f := fun k x => cost D x k) (fun k _ => cost_int k))
    (ib.const_mul (T.A+T.B))
    (show (fun x => ∑ k ∈ P, cost D x k) ≤ (fun x => (T.A+T.B)*bell D x)
      from fun x => pointwise T L root x)
  rw [integral_const_mul] at h
  have z := mul_le_mul_of_nonneg_left moment (add_nonneg T.hA T.hB)
  exact h.trans (by linarith only [T.small,z])

variable [CompleteSpace R] [NormedAlgebra ℚ R] [Countable α]
open scoped Ring

omit [DecidableEq α] [CompleteSpace R] [NormedAlgebra ℚ R] [Countable α] in
include T in
lemma small (r : D.Rows μ) (L : Finset (ι × Word α)) :
    D.lists.Small μ L 1 := by
  have gain (k : ι × Word α) : D.lists.gain k = 1 := by
    change D.gain k.2 = 1
    simp [Data.gain,T.unit]
  exact ⟨zero_le_one,le_rfl,fun k _ => (gain k).le,
    fun k _ => Or.inl (by rw [gain,one_pow]), r L⟩

include T in
theorem ratio [IsProbabilityMeasure μ]
    (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ind : Owner.Lists.Independent μ) (e0 : E)
    (ib : Integrable (bell D) ν) (moment : ∫ x, bell D x ∂ν ≤ 24576)
    {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂μ
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ 1 := by
  have h := exponential_log μ D.form ind e0 (small T (rows T marg ib moment)) hx
  simp only [D.exponent_eq,one_pow] at h
  exact h

end
end YMCS.QuadraticSource
