import LoopTimeChargeInsertedBound
/-!
# Exact nonnegative winding correlation at finite level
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

def measured (β : ℝ) (k : ℕ) (f : Line N → ℂ) := inserted e β k f / Z N β k

lemma real_norm (d : EvenBox N) (p : 1 ≤ β) (k : ℕ) :
    0 < Z N β k := by
  obtain ⟨r,u⟩ := even_time d
  rw [total_real u]
  exact Complex.zero_lt_real.mpr (total_pos u k _ d p)

lemma measured_pos (d : EvenBox N) (p : 1 ≤ β) (k : ℕ)
    {f : Line N → ℂ} (h : PositiveType f) : 0 ≤ measured e β k f := by
  obtain ⟨r,u⟩ := even_time d
  rw [measured,div_eq_mul_inv,total_real u,← Complex.ofReal_inv]
  exact mul_nonneg (inserted_pos e (no_self d) (zero_le_one.trans p) k h)
    (Complex.zero_le_real.mpr (inv_pos.mpr (total_pos u k _ d p)).le)

theorem pair_decay (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {x y : Base N} (a : x ≠ y) (h : y.2 = x.2) {t : ℝ} (v : 0 ≤ t) :
    0 ≤ measured e β k (chargedPair x y m) ∧
    ‖measured e β k (chargedPair x y m)‖ ≤
      Real.exp ((4*fee β t - (m-2*(k:ℝ))*t) * (n+1)) := by
  refine ⟨measured_pos e d p k (pair_pos _ _ _),?_⟩
  rw [measured,norm_div,div_le_iff₀ (norm_pos_iff.mpr (real_norm d p k).ne')]
  exact inserted_norm e d (zero_le_one.trans p) k m a h v

end Charge

#print axioms Charge.real_norm
#print axioms Charge.measured_pos
#print axioms Charge.pair_decay

end YMCS.Torus.WilsonLoop.Time
