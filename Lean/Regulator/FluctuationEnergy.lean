import HighEnergy
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A 1 1))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

variable {m H : ℝ}

theorem whitening_price (c : Controls m H W) (t : ℝ) (X : Modes l M) :
    m * (∑ j, ‖offset W t X j‖^2) ≤ t^2 * ∑ i, ‖X i‖^2 := by
  have h := (c (offset W t X)).1
  rw [form_square,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at h
  exact h

theorem fluctuation_energy (c : Controls m H W) (a : 0 < m)
    (X : Modes l M) (x : X ∈ Window.balls l M (P.δ/P.t)) :
    energy (moved W P.t X) ≤ 8/(m*amplitude P) * YMCS.PhysicalRows.square P X := by
  have r := high_energy (offset W P.t X).ofLp
  have b := whitening_price W c P.t X
  have p := amplitude_pos P
  have e (i) : Input.clip P (X i) = X i := if_pos (x i)
  simp only [YMCS.PhysicalRows.square,e]
  refine r.trans ?_
  calc
    _ = (8/m) * (m * ∑ j, ‖offset W P.t X j‖^2) := by field_simp
    _ ≤ (8/m) * (P.t^2 * ∑ i, ‖X i‖^2) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by field_simp

end
end YMCS.Torus.Vacuum.Comparison
