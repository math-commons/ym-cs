import PulseMatrix

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

def diag := inner ℝ (W.op (pulse i.1 i.2)) (pulse i.1 i.2)

lemma diag_pos : 0 < diag W i := by
  exact W.positive _ fun e => by
    have a := pulse_diag i
    rw [e] at a
    exact zero_ne_one (show (0:ℝ) = 1 from a)

lemma dual_bound :
    1 ≤ diag W i * basis W i i := by
  let v := pulse i.1 i.2
  let w := inverse W v
  let q := diag W i
  have b : W.op w = v := right W v
  have d : inner ℝ v v = 1 := (test_axis v i).trans (pulse_diag i)
  have c : inner ℝ (W.op v) w = 1 := by rw [W.symm,b,d]
  have g : inner ℝ v w = basis W i i := by rw [real_inner_comm]; exact test_axis _ _
  have f : 0 ≤ inner ℝ (W.op (v + (-q) • w)) (v + (-q) • w) := by
    by_cases z : v + (-q) • w = 0
    · rw [z,map_zero,inner_zero_left]
    exact (W.positive _ z).le
  rw [HighForm.expand W.symm,map_smul,b,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,c,g] at f
  change 0 ≤ q + -q * (-q * basis W i i) + 2 * (-q * 1) at f
  exact le_of_mul_le_mul_left (a := q) (by linarith) (diag_pos W i)

variable (g : Moment (anchor l M) (inverse W) r D)

include g hr in
theorem diagonal : 0 < D ∧ 1 ≤ diag W i * D := by
  have p : ∀ j, ‖pulse i.1 i.2 j‖ ≤ Real.exp
      (r * dist (anchor l M i.1) (anchor l M j)) * 1 := by
    intro j
    rw [mul_one]
    refine le_trans ?_ (Real.one_le_exp (mul_nonneg hr dist_nonneg))
    by_cases e : j = i.1 <;> simp [e,pulse,axis_norm]
  have a := (PiLp.norm_apply_le _ i.2).trans (g i.1 (pulse i.1 i.2) 1 p)
  rw [mul_one,Real.norm_eq_abs] at a
  have b := (dual_bound W i).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) (diag_pos W i).le)
  exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le b) (diag_pos W i).le,b⟩

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
