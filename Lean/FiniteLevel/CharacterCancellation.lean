import PhaseLift
/-!
# Dyadic cancellation without a bound on multiplicities
Use the odd representatives u+Mz with u < M, z < W.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Projection
variable {s j u z M W k : ℕ}

namespace Phase
variable (f : Phase M W)

def line (s j u : ℕ) := ∑ z ∈ range W, f.value s j (u+M*z)
def kernel (s j : ℕ) := ∑ u ∈ (range M).filter Odd, f.line s j u

lemma line_small (s j u : ℕ) : ‖f.line s j u‖ ≤ (W:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [value,f.norm]

lemma vanishes (d : W ∣ M) (e : Even M) (m : 0 < M) (p : Odd u)
    (a : (j+s*u^2) % W ≠ 0) : f.line s j u = 0 := by
  have r : f.ratio s j u ≠ 1 := fun h => a (f.survives m p h)
  have y := geom_sum_mul (f.ratio s j u) W
  rw [f.closes,sub_self] at y
  have z := (mul_eq_zero.mp y).resolve_right (sub_ne_zero.mpr r)
  unfold line
  simp_rw [f.row_phase d e p]
  rw [← mul_sum,z,mul_zero]

lemma reduce (d : W ∣ M) (e : Even M) (m : 0 < M) (s j : ℕ) :
    f.kernel s j = ∑ u ∈ rows M W s j, f.line s j u := by
  symm
  apply sum_subset
  · intro i h
    simp only [rows,mem_filter] at h
    exact mem_filter.mpr ⟨h.1,h.2.1⟩
  intro i h v
  have q := mem_filter.mp h
  exact f.vanishes d e m q.2 (fun t => v (mem_filter.mpr ⟨q.1,q.2,t⟩))

theorem cancel (h : Phase M (2^k)) (d : 2^k ∣ M) (e : Even M)
    (m : 0 < M) (a : Odd s) (j : ℕ) : ‖h.kernel s j‖ ≤ 4*(M:ℝ) := by
  rw [h.reduce d e m]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u _ => h.line_small s j u)).trans
  rw [sum_const,nsmul_eq_mul]
  exact_mod_cast row_count (j:=j) a d

end Phase
end Projection

#print axioms Projection.Phase.line_small
#print axioms Projection.Phase.vanishes
#print axioms Projection.Phase.reduce
#print axioms Projection.Phase.cancel

end FiveBox
end YMCS.Marked.FiniteLevel
