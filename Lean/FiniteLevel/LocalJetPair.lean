import LocalJetTwice
/-!
# The actual two-label numerator and its single-label denominator
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence YMCS.TagMoment YMCS.TagStep
open YMCS.MarkedIntegral YMCS.Marked.Rows MeasureTheory
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (j : Fin 2 ↪ ι)
  (tag : α → Option (Fin 2)) (v : α → ℂ)

variable [LinearOrder ι] [Fintype ι] (row : Row V P) (hv : ∀ a, ‖v a‖ ≤ 1)
  (hit : Support V j tag) (μ : Measure E)

def knobs (z y : ℂ) (i : Fin 2) := if i = 0 then z else y

def tally (tag : α → Option (Fin 2)) (i : Fin 2) (m : α →₀ ℕ) :=
  ∑ a ∈ m.support, if tag a = some i then m a else 0

theorem tally_power (z y : ℂ) (m : α →₀ ℕ) :
    power (marked tag v (knobs z y)) m =
    z ^ tally tag 0 m * (y ^ tally tag 1 m * power v m) := by
  unfold power tally Finsupp.prod
  rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  cases t : tag a with
  | none => simp [marked,t]
  | some i =>
    fin_cases i <;> simp [marked,t,knobs,mul_pow]

include hv in
lemma knob_rate {z y : ℂ} (a : ‖z‖ ≤ 1) (b : ‖y‖ ≤ 1) (x : α) :
    ‖marked tag v (knobs z y) x‖ ≤ 1 := by
  unfold marked
  split
  · exact hv x
  rw [norm_mul]
  exact mul_le_one₀ (by unfold knobs; split <;> assumption) (norm_nonneg _) (hv _)

def nu (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Parameters) (μ : Measure E) := Conditioned.product (ι:=ι) μ (P.δ/P.t)

include hv row hit

theorem both (z y : ℂ) :
    actual V P μ (active j {0,1}) (marked tag v (knobs z y)) =
    response (nu ι E P μ)
      (weightB (density V P tag v) (F V P tag v 1) y) (F V P tag v 0) z := by
  have e := congrFun (generate V P j tag v row hv μ hit (knobs z y)) {0,1}
  unfold Z at e
  rw [e]
  simp only [TiltProduct.gen,tilt,prod_insert (by decide : (0:Fin 2) ∉ ({1} : Finset (Fin 2))),prod_singleton,
    knobs,if_true,if_neg (by decide : (1:Fin 2) ≠ 0),response,weightB,nu,← mul_assoc,
    mul_right_comm (density V P tag v _)]

theorem right_only (z y : ℂ) :
    actual V P μ ((active j {0,1}).erase (j 0)) (marked tag v (knobs z y)) =
    ∫ X, weightB (density V P tag v) (F V P tag v 1) y X ∂nu ι E P μ := by
  have e := congrFun (generate V P j tag v row hv μ hit (knobs z y)) {1}
  rw [erase j {1} (by decide : (0:Fin 2) ∉ ({1} : Finset (Fin 2)))]
  simpa only [Z,TiltProduct.gen,tilt,prod_singleton,knobs,one_ne_zero,if_false,weightB,nu] using e

#print axioms tally_power
#print axioms knob_rate
#print axioms both
#print axioms right_only

end YMCS.Curvature.Jet
