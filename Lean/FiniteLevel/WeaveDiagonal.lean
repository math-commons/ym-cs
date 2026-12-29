import WeaveWheel
/-!
# A single diagonal perturbation is bounded by the unperturbed history maximum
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


variable {L : Type} [Fintype L] [Nonempty L] {T : L → Mat I}

theorem diagonal_bound {K C : ℝ} (e : n+1 = m+m)
    (r : ∀ i, ∃ j, T j = (T i)ᴴ)
    (base : ∀ f : Fin (n+1) → L, ‖trace (wheel (fun i => T (f i)))‖ ≤ K)
    (f : Fin (n+1) → L) (p : 0 ≤ C) (z : I → ℂ) (a : ∀ i, ‖z i‖ ≤ C) :
    ‖trace (wheel (fun i => T (f i)) * Matrix.diagonal z)‖ ≤ C*K := by
  rcases p.eq_or_lt with h|h
  · subst C
    have d : z = 0 := funext fun i => norm_le_zero_iff.mp (a i)
    simp [d]
  let u (i : I) := z i / (C:ℂ)
  have d : ‖Matrix.diagonal u‖ ≤ 1 := by
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_one h]
    exact a i
  have v : Run (fun X => ∃ i, T i = X) (n+1) 0 (wheel (fun i => T (f i))) := by
    rw [rotate_order]
    exact from_order (fun i => f (finRotate _ i))
  have q := watch e r base (.mark d v)
  rw [trace_mul_comm] at q
  have l : Matrix.diagonal z = (C:ℂ) • Matrix.diagonal u := by
    ext i j
    by_cases b : i = j
    · subst j
      simp [u,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]
    · simp [diagonal_apply_ne _ b]
  rw [l,mul_smul_comm,trace_smul,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left q h.le

#print axioms diagonal_bound

end Interlace
end YMCS.Torus.WilsonLoop.Time
