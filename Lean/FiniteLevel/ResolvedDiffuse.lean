import ResolvedShell
/-!
# Every fixed Wilson trace level set is Haar null
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}


open Colour
open scoped ENNReal

lemma roots {t : ℝ} {v : Triple} (h : v ≠ 0) :
    (volume : Measure ℝ) {x | equation t (x,v)} = 0 := by
  let s := Real.sqrt (t^2 * ‖v‖^2 / (1-t^2))
  have p : {x | equation t (x,v)} ⊆ ({s,-s} : Set ℝ) := by
    intro x a
    change x^2 * (1-t^2) = t^2 * ‖v‖^2 at a
    have ne : 1-t^2 ≠ 0 := by
      intro e
      rw [e,mul_zero,show t^2 = 1 by linarith only [e],one_mul] at a
      exact (by positivity : 0 < ‖v‖^2).ne a
    have c : s = |x| := by
      unfold s
      rw [← a,mul_div_cancel_right₀ _ ne,Real.sqrt_sq_eq_abs]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,c]
    rcases le_total 0 x with u|u
    · exact .inl (abs_of_nonneg u).symm
    exact .inr (by rw [abs_of_nonpos u,neg_neg])
  exact measure_mono_null p ((Set.finite_singleton _).insert _ |>.measure_zero _)

theorem null_cone (t : ℝ) : Forest.slab {z | equation t z} = 0 := by
  have m : MeasurableSet {z | equation t z} := by
    unfold equation
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Forest.slab,Measure.prod_apply_symm m]
  have v : ∀ᵐ y : Triple ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  exact (lintegral_congr_ae (v.mono fun _ h => roots h)).trans lintegral_zero

theorem atom (t : ℝ) : haar {g | scalar g = t} = 0 := by
  have h := (Angular.shell_positive volume).ne'
  have e := Angular.angular_fraction Forest.slab h
    (measurableSet_eq_fun scalar_cont.measurable (measurable_const (a:=t)))
  have z := measure_mono_null (fiber t) (null_cone t)
  exact (mul_eq_zero.mp (e.symm.trans z)).resolve_right h

#print axioms roots
#print axioms null_cone
#print axioms atom

end YMCS.Resolved
