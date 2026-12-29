import CurlDivision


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


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)
variable (F : Axis → Axis → Mode M → ℂ) (o : Site M)

variable {s₀ B₀ : ℝ}

def Samples (s₀ B₀ : ℝ) (f : Mode M → ℂ) :=
  ∀ k : Axis, ∃ G : Mode M → ℂ → ℂ,
    (∀ q z, ‖z‖ ≤ s₀ → DifferentiableAt ℂ (G q) z ∧ ‖G q z‖ ≤ B₀) ∧
    ∀ {a : Mode M} {z : ℂ}, Along a k z → ‖z‖ ≤ s₀ → ∀ q, G q z = f (q+a)

def decayAt (s : ℝ) := s/(2*Real.pi)*Real.log 2/3

lemma decay_pos (p₀ : 0 < s₀) : 0 < decayAt s₀ := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold decayAt
  positivity

variable (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀)
include p₀ q₀ v₀ in
lemma decay_bound (f : Mode M → ℂ) (h : Samples s₀ B₀ f) :
    ‖rowCoef (y-o) f‖ ≤ 2*B₀ * Real.exp (-decayAt s₀ * dist (locate o) (locate y)) := by
  obtain ⟨k,g⟩ := Schur.Window.max_side o y
  obtain ⟨G,w,e⟩ := h k
  rw [dist_comm,neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans ?_ (axis_coefficient (k := k) (y-o) f G p₀ v₀ q₀ w e)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left g (decay_pos p₀).le).trans_eq (by unfold decayAt; ring)

include p₀ q₀ v₀ in
lemma price_wave (f : Mode M → ℂ) (h : Samples s₀ B₀ f) :
    ∑ y, |(rowCoef (y-o) f).re| * Real.exp (decayAt s₀ / 2 * dist (locate o) (locate y)) ≤
      2*B₀ * RootCount.price 3 (decayAt s₀ / 2) 0 := by
  have g := decay_pos p₀
  have t : ∑ y : Site M, Real.exp (-(decayAt s₀ / 2) * dist (locate o) (locate y)) ≤
      RootCount.price 3 (decayAt s₀ / 2) 0 := by
    refine le_trans ?_ (VacuumDensity.count g o)
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun y _ => single_le_sum
      (f := fun _ : Axis => Real.exp (-(decayAt s₀ / 2) * dist (locate o) (locate y)))
      (fun _ _ => by positivity) (mem_univ 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*B₀))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (decay_bound y o p₀ q₀ v₀ f h)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
