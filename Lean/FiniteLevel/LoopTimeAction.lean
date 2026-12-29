import LoopTimeMixture
/-!
# An exact cutoff by total action with volume-independent signed tail
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

open Vacuum.Forest LocalDet Near Layer Mirror

def action (S : Finset (Place N)) (U : Field N) := ∑ e ∈ S, SiteCut.mark true e U

def excess (β T : ℝ) (S : Finset (Place N)) : C(Field N,ℝ) :=
  ⟨fun U => β/2 * action S U - T,
    (continuous_const.mul (continuous_finsetSum _ fun e _ => mark_cont _ e)).sub continuous_const⟩

def carrierPhase (β w : ℝ) : C(ℝ,ℂ) :=
  ⟨fun x => phase w (β/2*x),by unfold phase; fun_prop⟩

lemma carrier_norm (β w x : ℝ) : ‖carrierPhase β w x‖ = 1 := phase_norm _ _

lemma phase_sum {ι : Type} (f : ι → ℝ) (s : Finset ι) (w : ℝ) :
    phase w (∑ i ∈ s, f i) = ∏ i ∈ s, phase w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s h ih => rw [sum_insert h,prod_insert h,phase_add,ih]

lemma wave_factor (β T w : ℝ) (S : Finset (Place N)) :
    wave (excess β T S) w =
      ((Real.exp (-T):ℂ) * phase w (-T)) • polynomial β (carrierPhase β w) S 0 := by
  apply ContinuousMap.ext
  intro U
  rw [wave_apply,ContinuousMap.smul_apply,smul_eq_mul,poly_eval]
  simp only [excess,action,ContinuousMap.coe_mk,sub_eq_add_neg,mul_sum,
    Real.exp_add,Real.exp_sum,phase_add,phase_sum,carrierPhase,
    Complex.ofReal_mul,Complex.ofReal_prod,bead,mul_zero,add_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
    prod_mul_distrib]
  ring

lemma scale {B : ℝ} {q : Weight N} (e : Controlled β k B q) (a : ℂ) :
    Controlled β k (‖a‖*B) (a • q) := by
  intro L
  rw [mul_smul_comm,map_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (e L) (norm_nonneg _)

variable {c D : ℝ}

theorem action_tail (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (u : Funded N β k D c) (S : Finset (Place N)) (T : ℝ) :
    Controlled β k (Real.exp (-T) * (Real.exp c * 4)^S.card) (tail (excess β T S)) := by
  apply tail_control
  intro w
  rw [wave_factor]
  have h := scale (phase_bound d b p u (carrier_norm β w) S)
    ((Real.exp (-T):ℂ) * phase w (-T))
  simpa only [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using h

def retain (β T : ℝ) (S : Finset (Place N)) := 1 - tail (excess β T S)

lemma retained {T : ℝ} {S : Finset (Place N)} {U : Field N} (a : retain β T S U ≠ 0) :
    β/2 * action S U < T := by
  by_contra! g
  have e : soft (excess β T S U) = 1 := soft_one (sub_nonneg.mpr g)
  apply a
  change 1 - (soft (excess β T S U):ℂ) = 0
  rw [e,Complex.ofReal_one,sub_self]

end Ribbon

#print axioms Ribbon.carrier_norm
#print axioms Ribbon.phase_sum
#print axioms Ribbon.wave_factor
#print axioms Ribbon.scale
#print axioms Ribbon.action_tail
#print axioms Ribbon.retained

end YMCS.Torus.WilsonLoop.Time
