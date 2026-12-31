import JetChartBands
/-!
# Local high-field probes of the signed bulk action

All occupied sites are allowed to vary independently in their unit
ball. Constants will depend only on their number.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

def letter (a : α) := v a * V.term P X a

def pulse (S : Finset ι) (X : ι → Colour.Triple) :=
  (∀ i, ‖X i‖ ≤ 1) ∧ (∀ i, i ∉ S → X i = 0)

lemma clip_eq {S : Finset ι} (h : pulse S X) (i : ι) :
    Input.clip P (X i) = X i :=
  if_pos ((h.1 i).trans ((le_div_iff₀ P.tp).mpr (by simpa using P.td)))

lemma occupied {S : Finset ι} (h : pulse S X) (a : α)
    (ne : letter V P v X a ≠ 0) : ∃ i ∈ S, i ∈ V.S a := by
  let j : Fin (V.d a) := ⟨0,V.count a⟩
  refine ⟨_,?_,V.incl a j⟩
  by_contra q
  have e : V.coord a j 0 = 0 := by
    exact norm_le_zero_iff.mp (by simpa using V.unit a j 0)
  apply ne
  have t : (∏ i, V.coord a i (Input.clip P (X (V.loc a i)))) = 0 :=
    prod_eq_zero (mem_univ j) (by rw [clip_eq P X h,h.2 _ q,e])
  rw [letter,Input.term,t,mul_zero,zero_smul,mul_zero]

lemma ratio_le : P.t/P.r ≤ 1 := by
  have d := (div_le_iff₀ P.rp).mp P.ball
  rw [div_le_one P.rp]
  have a := P.hc
  nlinarith [P.td,P.tp,P.rp,mul_le_mul_of_nonneg_right a (P.tp.trans_le P.td).le]

lemma price {S : Finset ι} (h : pulse S X) (a : α) {D : ℕ} (d : D ≤ V.p a)
    (hv : ‖v a‖ ≤ 1) : ‖letter V P v X a‖ ≤ V.charge P a * (P.t/P.r)^D := by
  have hp := P.tp
  have rp := P.rp
  have k : ‖∏ i, V.coord a i (Input.clip P (X (V.loc a i)))‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => by
      rw [clip_eq P X h]
      exact (V.unit a i _).trans (h.1 _))
  rw [letter,norm_mul,Input.term,norm_smul,norm_mul,Real.norm_of_nonneg (pow_nonneg hp.le _)]
  refine (mul_le_of_le_one_left (by positivity) hv).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) k)
    (norm_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (ratio_le P) d) (V.charge_nn P a))
  rw [Input.charge,div_pow]
  field_simp

#print axioms price
end YMCS.Curvature.Jet.Sparse
end
