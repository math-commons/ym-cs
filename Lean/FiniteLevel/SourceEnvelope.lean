import SourceDisk
/-!
# Charging any common continuous complex mark against half the action
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

def portion (β r : ℝ) (hr : 0 < r) (u : C(ℝ,ℂ)) : C(ℝ,ℂ) :=
  ⟨fun x => u (max x 0) / (↑(r * exp (β/2*max x 0)) : ℂ),
    (u.continuous.comp (continuous_id.max continuous_const)).div
      (by fun_prop) (fun _ => by
        simp only [ne_eq,Complex.ofReal_eq_zero]
        exact mul_ne_zero (hr.ne') (exp_pos _).ne')⟩

lemma portion_le (hr : 0 < r) (g : ∀ x, 0 ≤ x → ‖u x‖ ≤ r * exp (β/2*x)) (x : ℝ) :
    ‖portion β r hr u x‖ ≤ 1 := by
  change ‖u (max x 0) / (↑(r * exp (β/2*max x 0)) : ℂ)‖ ≤ 1
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hr (exp_pos _))]
  exact (div_le_one (mul_pos hr (exp_pos _))).mpr (g _ (le_max_right _ _))

lemma recover (β : ℝ) (hr : 0 < r) (u : C(ℝ,ℂ)) (S : Finset (Place N)) :
    ∏ e ∈ S, osc u e = ((r:ℂ)^S.card) •
      WilsonLoop.Time.Ribbon.polynomial β (portion β r hr u) S 0 := by
  ext U
  rw [ContinuousMap.prod_apply,ContinuousMap.smul_apply,smul_eq_mul,poly_eval,
    ← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  simp only [osc,bead,portion,ContinuousMap.coe_mk,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,add_zero,max_eq_left (mark_nn _ _ _),Complex.ofReal_mul]
  have a : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have b : (exp (β/2*mark true e U):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  field_simp

theorem complex_bound (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (hr : 0 < r)
    (g : ∀ x, 0 ≤ x → ‖u x‖ ≤ r * exp (β/2*x)) (S : Finset (Place N)) :
    Controlled β k ((r*(exp c * 4))^S.card) (∏ e ∈ S, osc u e) := by
  intro L
  rw [recover β hr,mul_smul_comm,map_smul,smul_eq_mul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
  exact mul_le_mul_of_nonneg_left (disk_control d b p w (portion_le hr g) S L)
    (pow_nonneg hr.le _)

#print axioms portion_le
#print axioms recover
#print axioms complex_bound

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
