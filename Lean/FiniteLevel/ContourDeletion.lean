import ContourRows
/-!
# Deletion estimate without any parity or small radius assumption on the integration law
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory OrderedExp CountWords Monomials Majorant
variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
    [MeasurableSpace R] [NormedCommRing R] {D : Data ι α E R}
    (T : Test D) [NormedAlgebra ℝ R] [BorelSpace R] [SecondCountableTopology R]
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
    [IsProbabilityMeasure μ]
    (ind : Owner.Lists.Independent μ) (e0 : E)
    (marg : ∀ i, Measure.map (fun X => X i) μ = ν)
    (ib : Integrable (bell D) ν) (moment : ∫ x, bell D x ∂ν ≤ 24576)
    (size : T.C*T.u ≤ 1/1048576) {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂μ
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂μ
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ D.s^2 :=
  D.actual ⟨id,MeasurePreserving.id _,MeasurableEmbedding.id,fun _ _ => rfl,
    fun a h => False.elim (by have := T.tag a; omega)⟩ (all_rows T marg ib moment size) ind e0 hx

#print axioms all_rows
#print axioms high_log

end YMCS.Contour
