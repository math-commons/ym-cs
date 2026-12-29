import NearestCharge
/-!
# The centered path gauges supply the full defect hypothesis with no small-field condition
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
open Ward.Path RootCount

open Vacuum.Forest
open LatticePaths

def sample (U : Field N) (m : ℝ) (j : State N) :=
  areaFactor * localEnergy U j.1 + wrapFactor * exp (-slow*m)

lemma sample_pos (U : Field N) (m : ℝ) (j : State N) : 0 ≤ sample U m j :=
  add_nonneg (mul_nonneg area_pos.le (local_nonneg _ _))
    (mul_nonneg wrap_pos.le (exp_pos _).le)

theorem supplied (U : Field N) {m : ℝ} (w : ∀ a, m ≤ ((N a).val:ℝ)) (j : State N) :
    Envelope (rotate (frame U j.1) U) j (sample U m j) := by
  refine ⟨sample_pos U m j,?_⟩
  intro b x near a
  have s := size_edge (j:=j) (b:=b) a near
  rw [sample,mul_add]
  have p := zero_le_one.trans (cost_ge j b)
  by_cases h : ∀ i, perimeter j.1 x a < (N i).val
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg p (mul_nonneg wrap_pos.le (exp_pos _).le))
    rw [← mul_assoc]
    exact (local_loop U j.1 x a h).trans (mul_le_mul_of_nonneg_right
      (area_bound s (Nat.cast_nonneg _)) (local_nonneg _ _))
  · push Not at h
    obtain ⟨i,u⟩ := h
    refine le_add_of_nonneg_of_le (mul_nonneg p (mul_nonneg area_pos.le (local_nonneg _ _))) ?_
    exact (defect_two _).trans (wrap_bound s ((w i).trans (Nat.cast_le.mpr u)) dist_nonneg)

lemma summed_energy (U : Field N) :
    ∑ j : State N, localEnergy U j.1 ≤ price 4 slow 0 * energy U := by
  unfold localEnergy energy
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (site_shell slow_pos (N:=N) (y,0,0))
    (sum_nonneg fun _ _ => de_nonneg _)

end LocalDet

#print axioms LocalDet.sample_pos
#print axioms LocalDet.supplied
#print axioms LocalDet.summed_energy

end FiveBox
end YMCS.Marked.FiniteLevel
