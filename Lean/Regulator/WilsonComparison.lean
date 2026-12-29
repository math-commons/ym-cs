import UniformMetric

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


open Real

variable {τ β : ℝ} {C : Cov M}

theorem Orbit.compare (r : Orbit τ M β C) (ht : 0 < τ) (a : Data M) :
    floorMetric τ * action (wilson M) a ≤ action C a ∧
      action C a ≤ ceilMetric τ * action (wilson M) a := by
  have hc := (Schur.history (r.history ht)).2.1
  have point (p : Mode M) :
      floorMetric τ * (2 * ∑ i, (a p i * conj (current (wilson M) a p i)).re) ≤
        2 * ∑ i, (a p i * conj (current C a p i)).re ∧
      2 * ∑ i, (a p i * conj (current C a p i)).re ≤
        ceilMetric τ * (2 * ∑ i, (a p i * conj (current (wilson M) a p i)).re) := by
    by_cases hp : p = 0
    · simp [hp,current]
    rw [wilson_force,force_pair hc a hp]
    simp only [mul_sum]
    exact ⟨sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (r.metric ht hp i j).1 (Complex.normSq_nonneg _),
      sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (r.metric ht hp i j).2 (Complex.normSq_nonneg _)⟩
  have lo := sum_le_sum (s := univ) fun p _ => (point p).1
  have hi := sum_le_sum (s := univ) fun p _ => (point p).2
  simp only [← mul_sum] at lo hi
  rw [← self hc,← self (wilson_pos M),pair,pair]
  constructor <;> linarith

/-- A cutoff-independent two-sided estimate on the actual Wilson
curvature, in the input coupling units of that step. -/
theorem Orbit.wilson (r : Orbit τ M β C) (ht : 0 < τ) (u : Angle M) :
    floorMetric τ * (β * faces u) ≤ value β C u ∧
    value β C u ≤ ceilMetric τ * (β * faces u) := by
  rw [← wilson_value (Schur.history (r.history ht)).1.le]
  exact r.compare ht _

theorem Orbit.high {C : Cov (fine l M)} (r : Orbit τ (fine l M) β C) (ht : 0 < τ)
    (u : Angle (fine l M)) :
    β * (floorMetric τ * faces u + (1 / (l.val * τ)) * links ((grid l M).full u)) ≤
      block β τ C 0 u := by
  have e : links ((0:Angle M) - (grid l M).full u) = links ((grid l M).full u) := by
    simp [links]
  rw [block,e]
  exact (le_of_eq (by ring)).trans (add_le_add_left (r.wilson ht u).1
    (β/l.val/τ * links ((grid l M).full u)))

end
end YMCS.Torus.Schur
