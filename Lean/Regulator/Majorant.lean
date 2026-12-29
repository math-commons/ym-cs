import CountWords
import Triple

/-!
# Deriving the rooted list bound from the weighted monomial sums

u here is u/r in the manuscript. z is δ/r. The scale s is t/u
in manuscript units. This uses only the law of one coordinate.
-/

namespace YMCS.Majorant
open Finset MeasureTheory OrderedExp CountWords Monomials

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
  cap : D.s*u*D.B ≤ z
  slot : ∀ a, D.d a ≤ D.degree a + 2
  pos : ∀ a, 1 ≤ D.degree a
  bound : ∀ a, 4^(D.S a).card * D.C a ≤ v a * (D.s*u)^D.degree a
  unit : ∀ q, q ∈ Set.range D.Q → 1 ≤ q
  size : C*u ≤ (2 : ℝ)⁻¹
  max : C*z ≤ 1/4
  rows : ∀ F : Finset α, ∀ e, (∑ a ∈ F with e ∈ D.S a, v a) ≤ C
  roots : ∀ F : Finset α, ∀ x,
    (∑ a ∈ F with x ∈ D.S a, ((D.S a).card : ℝ)*v a) ≤ C

variable {D} (T : Test D)

omit [LinearOrder ι] in
theorem scaled {q a : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hs : a*q ≤ 1)
    {j d p : ℕ} (hd : d ≤ p+2) (hj : j ≤ p) :
    a^p*q^d ≤ (a*q)^j*q^2 := by
  calc
    _ ≤ a^p*q^(p+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hd) (by positivity)
    _ = (a*q)^p*q^2 := by rw [pow_add,mul_pow,mul_assoc]
    _ ≤ _ := by
      have : 0 ≤ q := by linarith
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) hs hj) (by positivity)

include T in
lemma slot (a : α) (e : ι) (x : E) {j : ℕ} (hj : j ≤ D.degree a) :
    4^(D.S a).card * D.factor e a (D.Q x) ≤
      T.v a * ((D.s*T.u*D.Q x)^j*D.Q x^2) := by
  have ha := mul_nonneg D.pos.le T.hu
  have hq := T.unit _ ⟨x,rfl⟩
  have cap := (mul_le_mul_of_nonneg_left (D.top x) ha).trans T.cap
  have small : T.z ≤ 1 :=
    (le_mul_of_one_le_left T.hz T.hc).trans (T.max.trans (by norm_num))
  unfold Data.factor
  split
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (T.bound a) (pow_nonneg (D.Qnn x) _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (scaled hq ha (cap.trans small) (T.slot a) hj) (T.hv a)
  · rw [mul_zero]
    exact mul_nonneg (T.hv a)
      (mul_nonneg (pow_nonneg (mul_nonneg ha (D.Qnn x)) _) (sq_nonneg _))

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
    refine (slot T _ e x (T.pos (w 0))).trans ?_
    rw [pow_one]
    nlinarith only [show 0 ≤ D.s*T.v (w 0)*T.u^2*D.Q x^4 by positivity]
  · rw [if_neg (fun g => h g.2)]
    have hlo := T.pos (w 0)
    refine (slot T _ e x (show 2 ≤ D.degree (w 0) by omega)).trans ?_
    nlinarith only [show 0 ≤ D.s^2*T.v (w 0)*T.u*D.Q x^3 by positivity]

include T in
lemma long (n : ℕ) (w : Fin (n+2) → α) (e : ι) (x : E) :
    ∏ i, (4^(D.S (w i)).card * D.factor e (w i) (D.Q x)) ≤
      D.s^2 * (∏ i, T.v (w i)) * (T.u^2 * D.Q x^6 * (T.z * D.Q x^2)^n) := by
  have q := D.Qnn x
  have hu := T.hu
  have hs := D.pos
  have cap := (mul_le_mul_of_nonneg_left (D.top x)
    (mul_nonneg hs.le hu)).trans T.cap
  refine (prod_le_prod (fun _ _ => mul_nonneg (by positivity) (D.factor_nn _ _ q))
    (fun i _ => slot T _ e x (T.pos (w i)))).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_one,pow_add]
  let y := D.s*T.u*D.Q x*D.Q x^2
  have vl : 0 ≤ ∏ i, T.v (w i) := prod_nonneg fun _ _ => T.hv _
  have yp : 0 ≤ y := by unfold y; positivity
  have yp' := pow_le_pow_left₀ yp (mul_le_mul_of_nonneg_right cap (sq_nonneg _)) n
  calc
    _ ≤ (∏ i, T.v (w i)) * ((T.z*D.Q x^2)^n * y^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right yp' (sq_nonneg _)) vl
    _ = _ := by unfold y; ring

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

def cost (D : Data ι α E R) (x : E) (k : ι × Word α) :=
  D.envelope k.1 k.2 x * 4^(D.lists.S k).card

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
lemma no_owner (e : ι) (w : Word α) (x : E)
    {j} (miss : e ∉ D.H (w.2 j)) : D.envelope e w x = 0 := by
  have h : D.factor e (w.2 j) (D.Q x) = 0 := if_neg miss
  have z : ∏ i, D.factor e (w.2 i) (D.Q x) = 0 := prod_eq_zero (mem_univ j) h
  simp [Data.envelope,Data.raw,z]

theorem cost_zero (k : ι × Word α) (x : E) {root : ι} (hk : root ∈ D.lists.S k)
    (bad : ¬ok D.S root k) : cost D x k = 0 := by
  by_cases h : ∀ j, k.1 ∈ D.H (k.2.2 j)
  · have hh : ∀ j, k.1 ∈ D.S (k.2.2 j) := fun j => D.sub _ (h j)
    have all : ∀ a ∈ letters k, k.1 ∈ D.S a := by
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact hh j
    apply False.elim
    apply bad
    refine ⟨all,?_⟩
    rcases mem_insert.mp hk with rfl | hb
    · exact ⟨_,List.mem_ofFn.mpr ⟨0,rfl⟩,hh 0⟩
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [cost,no_owner _ _ _ hj, zero_mul]

def bell (D : Data ι α E R) (x : E) : ℝ :=
  D.Q x ^6 * Real.exp (D.Q x ^2 / 4)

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

omit [DecidableEq α] in
lemma cost_int (k : ι × Word α) :
    Integrable (fun x => cost D x k) ν := by
  obtain ⟨M,hM⟩ := D.env_bounded k.1 k.2
  have hi : Integrable (D.envelope k.1 k.2) ν := by
    refine Integrable.of_bound (D.env_meas _ _).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (D.env_nn _ _ _)]
    exact hM _
  exact hi.mul_const _

omit [DecidableEq α] [IsProbabilityMeasure ν] in
lemma marginal (marg : ∀ i, Measure.map (fun X => X i) μ = ν) (k : ι × Word α) :
    D.lists.w μ k * 4 ^ (D.lists.S k).card = ∫ x, cost D x k ∂ν := by
  unfold cost
  rw [integral_mul_const, ← marg k.1,integral_map (measurable_pi_apply k.1).aemeasurable
    (D.env_meas _ _).aestronglyMeasurable]
  rfl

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
end YMCS.Majorant
