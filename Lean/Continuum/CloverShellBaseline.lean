import CloverShellMass
/-! Identify the unconditioned cost with the geometric mean majorant already used for signed tails. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

open Torus.Vacuum.Forest

lemma total_pure (q : 0 ≤ β) (N : Shape) : mass N (Torus.gauge β) = ‖Z N β 0‖ := by
  have h : Z N β 0 = (mass N (Torus.gauge β):ℂ) := by
    simp only [Z,zero_density,integral_complex_ofReal,mass]
  rw [h,Complex.norm_real,Real.norm_of_nonneg (both_positive q 0 N).1.le]

lemma raw_power (N : Shape) (β : ℝ) (k : ℤ) :
    square β (weight N β k) =
      (‖Z N β 0‖ / ‖Z N β k‖)^2 * mass N (paired β k) := by
  rw [square,mass,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [weight,norm_mul,norm_div,mul_pow,paired]
  ring

theorem mass_start (q : 0 ≤ β) (N : Shape) (k : ℤ) :
    massAt (∅ : Set (Site N)) β k = ratio N β k ^ 2 := by
  rw [massAt,marginal,relax_empty,power,raw_power,ratio,majorant,div_pow,div_pow,
    Real.sq_sqrt (mul_pos (both_positive q k N).1 (both_positive q k N).2).le,total_pure q]
  have p := zpos q 0 N
  have b := zpos q k N
  field_simp

lemma mass_upper (q : 0 ≤ β) (T : Set (Site N)) (k : ℤ) :
    massAt T β k ≤ ratio N β k ^ 2 :=
  (mass_mono (Set.empty_subset T) β k).trans_eq (mass_start q N k)

end YMCS.Marked.Shell
end
