import NormalOutside
/-!
# A finite polynomial truncation with a single analytic radius for all modes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


namespace Test

def total (p : ℕ → Test ι) (m : ℕ) : Test ι where
  support := (range m).biUnion (fun i => (p i).support)
  coeff k := ∑ i ∈ range m, if k ∈ (p i).support then (p i).coeff k else 0

lemma eval_total (p : ℕ → Test ι) (m : ℕ) (x : ι → ℂ) :
    (total p m).eval x = ∑ i ∈ range m, (p i).eval x := by
  simp only [eval,total,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [ite_mul,zero_mul, ← sum_filter]
  congr 1
  ext k
  exact mem_filter.trans ⟨fun v => v.2, fun v =>
    ⟨mem_biUnion.mpr ⟨i,hi,v⟩,v⟩⟩

end Test

/-- The homogeneous Cauchy estimates on a complex ball of radius 2L.
Only equality on the inner ball is needed for the field. -/
structure Series (ι : Type*) [Fintype ι] where
  L : ℝ
  M : ℝ
  pos : 0 < L
  nn : 0 ≤ M
  f : (ι → ℂ) → ℂ
  p : ℕ → Test ι
  cost : ∀ j y, ‖(p j).eval y‖ ≤ M*(1/2)^j*(‖y‖/L)^j
  eq : ∀ y, ‖y‖ ≤ L → HasSum (fun j => (p j).eval y) (f y)

namespace Series
variable (s : Series ι)

def T (m : ℕ) := Test.total s.p m

lemma series {M : ℝ} :
    HasSum (fun j : ℕ => M*(1/2)^j) (2*M) := by
  rw [show 2*M = M*(1-1/2)⁻¹ by ring]
  exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left M

lemma bound (m : ℕ) (y : ι → ℂ) {r : ℝ} (h : 1 ≤ r) (u : ‖y‖ ≤ r*s.L) :
    ‖(s.T m).eval y‖ ≤ 2*s.M*r^m := by
  have nn := s.nn
  rw [T, Test.eval_total]
  refine (norm_sum_le _ _).trans ?_
  have a : 0 ≤ ‖y‖/s.L := div_nonneg (norm_nonneg _) s.pos.le
  calc
    _ ≤ ∑ j ∈ range m, s.M*(1/2)^j*r^m := by
      refine sum_le_sum fun j hj => (s.cost _ _).trans (mul_le_mul_of_nonneg_left ?_
        (by positivity))
      exact (pow_le_pow_left₀ a ((div_le_iff₀ s.pos).mpr u) j).trans
        (pow_le_pow_right₀ h (mem_range.mp hj).le)
    _ ≤ _ := by
      rw [← sum_mul]
      have hs := series (M := s.M)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans h) _)
      exact (hs.summable.sum_le_tsum (range m) (fun _ _ => by positivity)).trans_eq hs.tsum_eq

end Series

#print axioms Test.eval_total
#print axioms Series.bound

end YMCS.Normal
