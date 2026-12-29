import CurlCriterion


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
variable {s₀ B₀ : ℝ} (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀)

lemma column_zero (C₁ : Schur.Cov M) :
    ∑ a, mat C₁ q i a * Schur.k q a = 0 := by
  rw [mat_apply C₁ q i (Schur.k q)]
  simp [wedge,mul_comm]

lemma mode_zero (C : Schur.Cov (fine l M)) (τ : ℝ) :
    ∑ a, modeRow l τ C p i j a * Schur.k (foldMode l M p) a = 0 := by
  simp only [modeRow,wedge,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,column_zero,mul_zero,sub_zero]

lemma transverse (C : Schur.Cov (fine l M)) (τ : ℝ) :
    ∑ a, amplitude l τ C x i j a q * Schur.k q a = 0 := by
  simp only [amplitude,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  simp only [mul_assoc,← mul_sum]
  rw [← (mem_filter.mp hp).2,mode_zero,mul_zero]

lemma harmonic (C : Schur.Cov (fine l M)) (τ : ℝ) : amplitude l τ C x i j a 0 = 0 := by
  refine sum_eq_zero fun p hp => ?_
  simp [modeRow,(mem_filter.mp hp).2,mat,wedge,Schur.zero_k]

lemma action (v : Axis → ℂ) (u : Axis) :
    ∑ i, ∑ j, (if i = u then v j else 0) * wedge (Schur.k q) (Schur.Window.unit a) i j =
      Schur.k q u * v a - Schur.Window.unit a u * (∑ j, v j * Schur.k q j) := by
  rw [sum_eq_single u]
  · simp only [if_true,wedge,mul_sub,sum_sub_distrib]
    congr 1
    · simp [Schur.Window.unit,mul_ite,mul_comm]
    · rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  · intro y _ d
    simp [d]
  simp

lemma algebraic (C : Schur.Cov (fine l M)) (τ : ℝ) (q : Mode M) :
    ∃ z : Axis → Axis → ℂ, ∀ a, amplitude l τ C x i j a q =
      ∑ u, ∑ v, z u v * wedge (Schur.k q) (Schur.Window.unit a) u v := by
  by_cases g : q = 0
  · subst q
    exact ⟨fun _ _ => 0,fun a => by simp [harmonic]⟩
  obtain ⟨u,h⟩ : ∃ u, Schur.k q u ≠ 0 := by
    by_contra! e
    exact Schur.k_ne g (funext e)
  refine ⟨fun w v => (if w = u then amplitude l τ C x i j v q else 0) / Schur.k q u,fun a => ?_⟩
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [action a q (fun v => amplitude l τ C x i j v q),transverse,mul_zero,sub_zero,
    mul_div_cancel_left₀ _ h]

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
