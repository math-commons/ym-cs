import AxisLimit
import LocalizedPulse
import InverseDiagonal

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

variable (cap : Reference P L D h R D₀ δ) (f : LocalScore H P)
    (small : R*ρ ≤ δ/2) (d : LocalData B (adjusted P L ρ) G t η)
    (a : 0 < η) (m : 0 < t) (v : Describes t β A G)
    (g : Moment (anchor l M) (inverse H) r D)

include cap s e in
lemma axis_total : ‖SeriesGradient.total (axisPart (adjusted P L ρ)) (Pi.single i 1)‖ ≤
    highShell l r * R := by
  have q := sum_shell _ (corner_injection (M := M) (l := l)) i.1.val.1 h
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right q (zero_le_one.trans cap.positive)))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  have n : Starts 1 (axisPart (adjusted P L ρ) j) :=
    (exact_degree (Jet.pure _ 2)).smaller (by decide)
  exact (pulse_decay h i (Slice.corner l M j) n).trans
    (mul_le_mul_of_nonneg_left (axis_price h P L s e cap j) (Real.exp_pos _).le)

include cap s e small d old m v in
theorem axis_test :
    η^2/2 * diag H i ≤ highShell l r * R := by
  have z := trial_from_input B _ G old v d (adjusted_box h P L s e cap small)
  have u : ∀ j, Starts 3 ((adjusted P L ρ).rest j) :=
    fun j => ((starts_iff.mpr (cap.cubic j)).radial s.le e).times _
  have p := axis_total h P L s e i cap
  rw [read_axis B _ _ _ H old (pulse_box i) m z u
    (fun j => (inherited_order B _ G d j).smaller (by decide)),
    Complex.norm_real,Real.norm_eq_abs,quadratic,vector_single] at p
  exact (le_abs_self _).trans p

def Window (l : ℕ+) (r D D₀ R η : ℝ) :=
  0 < D ∧ 0 < D₀ ∧ 3*D*highShell l r ≤ 4*D₀*η^2 ∧ η^2 ≤ 2*highShell l r*R*D

include cap s e small d old m v g f in
theorem bounded_scale : Window l r D D₀ R η := by
  obtain ⟨j⟩ := some_slot l M
  obtain ⟨p,y⟩ := diagonal H h.le j g
  have t := actual_scale B h P G L H old s e cap f small d m v
  have b := axis_test B h P G L H old s e j cap small d m v
  have c := cap.multiplier
  rw [Propagation.factor] at c
  have w : 4*|P.coefficient| *η^2 = 1 := by
    simpa [abs_mul] using congrArg abs t
  have q := shell_pos l h
  have lo : 3*D*highShell l r ≤ 4*D₀*η^2 := calc
    _ = 4*(|P.coefficient| *(3*D*highShell l r))*η^2 := by
      linear_combination -(3*D*highShell l r)*w
    _ ≤ 4*D₀*η^2 := by gcongr
  have z := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) lo) (sq_nonneg η)
  refine ⟨p,by linarith,lo,?_⟩
  linarith [mul_le_mul_of_nonneg_left y (sq_nonneg η),mul_le_mul_of_nonneg_right b p.le]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
