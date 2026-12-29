import CountableRows
/-!
# Two bounds on a vertex suffice for the conditioned deletion estimate

We separate the small parameter for one or two tagged factors from the
bound used for all later factors. This generalizes the list estimates of
Majorant.lean. The first bound keeps the parity gain. The second uses the
integration radius only for the genuinely higher powers.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open Finset MeasureTheory OrderedExp CountWords Monomials Majorant
noncomputable section
variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
    [MeasurableSpace R] [NormedCommRing R] (D : Data ι α E R)

structure Test where
  u : ℝ
  z : ℝ
  C : ℝ
  v : α → ℝ
  hu : 0 ≤ u
  hz : 0 ≤ z
  hc : 1 ≤ C
  hv : ∀ a, 0 ≤ v a
  pos : ∀ a, 1 ≤ D.degree a
  tagged : ∀ a e x (j : ℕ), 1 ≤ j → j ≤ D.degree a → j ≤ 2 →
    4^(D.S a).card * D.factor e a (D.Q x) ≤ v a * ((D.s*u*D.Q x)^j*D.Q x^2)
  capped : ∀ a e x, 4^(D.S a).card * D.factor e a (D.Q x) ≤ v a * (z*D.Q x^2)
  unit : ∀ q, q ∈ Set.range D.Q → 1 ≤ q
  size : C*u ≤ (2 : ℝ)⁻¹
  max : C*z ≤ 1/4
  rows : ∀ F : Finset α, ∀ e, (∑ a ∈ F with e ∈ D.S a, v a) ≤ C
  roots : ∀ F : Finset α, ∀ x,
    (∑ a ∈ F with x ∈ D.S a, ((D.S a).card : ℝ)*v a) ≤ C

variable {D} (T : Test D)

include T in
lemma one (a : α) (e : ι) (x : E) (w : Fin 1 → α) (eq : w 0 = a) :
    4^(D.S a).card * D.factor e a (D.Q x) ≤
      D.gain ⟨0,w⟩ * (T.v a * price T.u T.z (D.Q x) 0) := by
  subst a
  have hp := D.pos
  have hv := T.hv (w 0)
  have hu := T.hu
  have hq := D.Qnn x
  rw [price,Data.gain]
  by_cases h : D.degree (w 0) = 1
  · rw [if_pos (And.intro rfl h)]
    refine (T.tagged _ e x 1 le_rfl (T.pos (w 0)) (by decide)).trans ?_
    rw [pow_one]
    nlinarith only [show 0 ≤ D.s*T.v (w 0)*T.u^2*D.Q x^4 by positivity]
  · rw [if_neg (fun g => h g.2)]
    have hlo := T.pos (w 0)
    refine (T.tagged _ e x 2 (by decide) (by omega) le_rfl).trans ?_
    nlinarith only [show 0 ≤ D.s^2*T.v (w 0)*T.u*D.Q x^3 by positivity]

include T in
lemma long (n : ℕ) (w : Fin (n+2) → α) (e : ι) (x : E) :
    ∏ i, (4^(D.S (w i)).card * D.factor e (w i) (D.Q x)) ≤
      D.s^2 * (∏ i, T.v (w i)) * (T.u^2 * D.Q x^6 * (T.z * D.Q x^2)^n) := by
  have q := D.Qnn x
  have hu := T.hu
  have hs := D.pos
  let y := min (D.s*T.u*D.Q x*D.Q x^2) (T.z * D.Q x^2)
  have yz : y ≤ T.z * D.Q x^2 := min_le_right _ _
  have yu : y ≤ D.s*T.u*D.Q x*D.Q x^2 := min_le_left _ _
  have hz := T.hz
  have yp : 0 ≤ y := by unfold y; positivity
  have step (a : α) :
      4^(D.S a).card * D.factor e a (D.Q x) ≤ T.v a * y := by
    unfold y
    rw [mul_min_of_nonneg _ _ (T.hv a)]
    refine le_min ?_ (T.capped a e x)
    simpa only [pow_one] using T.tagged a e x 1 le_rfl (T.pos a) (by decide)
  refine (prod_le_prod (fun _ _ => mul_nonneg (by positivity) (D.factor_nn _ _ q))
    (fun i _ => step (w i))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add]
  have vl : 0 ≤ ∏ i, T.v (w i) := prod_nonneg fun _ _ => T.hv _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ yp yz n)
    (pow_le_pow_left₀ yp yu 2) (sq_nonneg _) (by positivity)) vl).trans_eq ?_
  ring

include T in
theorem envelope (e : ι) (w : Word α) (x : E) :
    D.envelope e w x * (∏ j, (4:ℝ)^(D.S (w.2 j)).card) ≤
      (∏ j, T.v (w.2 j))*price T.u T.z (D.Q x) w.1 := by
  rw [Data.envelope,Data.raw,div_mul_eq_mul_div,
    mul_assoc, mul_comm (∏ j, D.factor e (w.2 j) (D.Q x)), ← prod_mul_distrib,
    div_le_iff₀ (D.gain_pos w)]
  rcases w with ⟨(_|n),w⟩
  · simpa [mul_comm] using one T (w 0) e x w rfl
  · have g : D.gain ⟨n+1,w⟩ = D.s^2 := if_neg (by simp)
    rw [g]
    simp only [price]
    refine (mul_le_mul_of_nonneg_left (long T n w e x) (by positivity :
      (0:ℝ) ≤ (((n+2).factorial : ℝ)⁻¹))).trans_eq ?_
    ring

variable [NormedAlgebra ℝ R] [BorelSpace R] [SecondCountableTopology R]
    [Countable ι] [NormOneClass R]

include T in
theorem cost_le (k : ι × Word α) (x : E) {root : ι} (hk : ok D.S root k) :
    cost D x k ≤ ListRow.mass T.v (letters k)*price T.u T.z (D.Q x) k.2.1 := by
  have he : k.1 ∈ univ.biUnion (fun j => D.S (k.2.2 j)) :=
    mem_biUnion.mpr ⟨0,mem_univ _,hk.1 _ (List.mem_ofFn.mpr ⟨0,rfl⟩)⟩
  have subset : D.lists.S k = univ.biUnion (fun j => D.S (k.2.2 j)) :=
    insert_eq_of_mem he
  rw [mass_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (D.env_nn _ _ _)) (envelope T _ _ _)
  rw [prod_pow_eq_pow_sum,subset]
  exact pow_le_pow_right₀ (by norm_num) card_biUnion_le

omit [NormedAlgebra ℝ R] [BorelSpace R] [SecondCountableTopology R]
    [Countable ι] [NormOneClass R] in
include T in
theorem price_le (x : E) :
    totalPrice T.C T.u T.z (D.Q x) ≤ 2*(T.C*T.u)*bell D x := by
  have hc := T.hc
  have hu := T.hu
  have hz := (mul_le_mul_of_nonneg_right T.max (sq_nonneg (D.Q x))).trans_eq
    (show 1/4*(D.Q x)^2 = (D.Q x)^2/4 by ring)
  have h := Triple.list_point (T.unit _ ⟨x,rfl⟩) (mul_nonneg (zero_le_one.trans hc) hu)
    T.size hz
  have h2 : T.C*T.u^2*D.Q x^4 ≤ (T.C*T.u)^2*D.Q x^4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : T.C ≤ T.C^2) (sq_nonneg _)) (by positivity)
  unfold totalPrice bell
  linarith only [h,h2]

variable [DecidableEq α]
include T in
theorem point (root : ι) (L : Finset (ι × Word α)) (x : E) :
    ∑ k ∈ L with root ∈ D.lists.S k, cost D x k ≤ 2*(T.C*T.u)*bell D x := by
  refine (dominate _ D.S root T.hv (zero_le_one.trans T.hc) T.rows
    (fun F => T.roots F root) _ _ (price_nn T.hu T.hz (D.Qnn x))
    (fun k _ hk => cost_le T k x hk)
    (fun k hk bad => cost_zero k x (mem_filter.mp hk).2 bad)
    (sum_price (zero_le_one.trans T.hc) T.hu T.hz (D.Qnn x))).trans (price_le T x)

variable {μ : Measure (ι → E)} {ν : Measure E} [IsProbabilityMeasure ν]

include T in
theorem all_rows (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ib : Integrable (bell D) ν) (moment : ∫ x, bell D x ∂ν ≤ 24576)
    (size : T.C*T.u ≤ 1/1048576) : D.Rows μ := by
  intro L root
  let P := L.filter (fun k => root ∈ D.lists.S k)
  simp_rw [marginal (D := D) marg]
  rw [← integral_finsetSum P (f := fun k x => cost D x k) (fun k _ => cost_int k)]
  have h := integral_mono
    (integrable_finsetSum P (f := fun k x => cost D x k) (fun k _ => cost_int k))
    (ib.const_mul (2*(T.C*T.u)))
    (show (fun x => ∑ k ∈ P, cost D x k) ≤ (fun x => 2*(T.C*T.u)*bell D x)
      from fun x => point T root L x)
  rw [integral_const_mul] at h
  have nn := mul_nonneg (zero_le_one.trans T.hc) T.hu
  exact h.trans (by linarith only [size,mul_le_mul_of_nonneg_left moment nn])

open scoped Ring
include T in
theorem high_log [Countable (ι × Word α)] [NormedAlgebra ℚ R] [CompleteSpace R]
    [IsProbabilityMeasure μ] (hp : D.Parity μ)
    (ind : Owner.Lists.Independent μ) (e0 : E)
    (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ib : Integrable (bell D) ν) (moment : ∫ x, bell D x ∂ν ≤ 24576)
    (size : T.C*T.u ≤ 1/1048576) {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂μ
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ D.s^2 :=
  D.actual hp (all_rows T marg ib moment size) ind e0 hx

end

#print axioms envelope
#print axioms high_log
end YMCS.Mixed
