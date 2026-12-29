import BulkThree
import PeriodBound
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

def spreadCost (M : Shape) (n : ℕ) :=
  2*(n:ℝ)/(M 2).val + 2*(n:ℝ)/(M 0).val + 2*(n:ℝ)/(M 1).val

lemma compare_axis (s : M ≤ N) (i : Axis) :
    units r (M i).val ≤ units r (N i).val := by
  unfold units
  have k : (M i).val ≤ (N i).val := s i
  exact div_le_div_of_nonneg_right (by exact_mod_cast k) (by positivity)

theorem Readable.span (h : Readable z) (f : Full (r+1) D) (d : Half (r+1) H)
    (p : Tall (2*(r+1)) M) (s : M ≤ N) :
    0 ≤ unitP (r+1) z M - unitP (r+1) z N ∧
    unitP (r+1) z M - unitP (r+1) z N ≤
      spreadCost M (r+1)*(2*log (z H)-log (z D)) := by
  obtain ⟨W,e⟩ := h r
  have v (i : Axis) : 2*(r+1) ≤ (N i).val := (p i).trans (s i)
  have k := W.grid.three_gap (units_hi (p 2)) (units_hi (p 0)) (units_hi (p 1))
    (compare_axis s 2) (compare_axis s 0) (compare_axis s 1)
    (units_mesh (p 2)) (units_mesh (p 0)) (units_mesh (p 1))
    (units_mesh (v 2)) (units_mesh (v 0)) (units_mesh (v 1))
  rw [readP W e M,readP W e N,readSurplus W e f d] at k
  simpa only [spreadCost,units,Nat.cast_add,Nat.cast_one,div_div_eq_mul_div] using k

end
end YMCS.Torus.Bridge.Chart
