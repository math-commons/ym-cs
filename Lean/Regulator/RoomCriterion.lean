import SeparatePrices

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

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

open Smoothing.MatrixData
namespace Criterion

def Strict (l : ℕ+) (c : ℝ) :=
  0 ≤ c ∧ 16*c < 1/4 ∧ (l.val:ℝ)^4 * (16*c)^5 < 1/4

theorem room (k : Strict l c) :
    ∃ η δ γ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 8*c+4*η ≤ δ/2 ∧
      0 < γ ∧ ∀ r, r ≤ γ → loss l r δ ≤ 1/4 := by
  obtain ⟨n,p,h⟩ := k
  have f : Continuous (fun η => loss l η (16*c+8*η)) := by unfold loss; fun_prop
  have m : loss l 0 (16*c+8*0) < 1/4 := by simpa [loss] using h
  have g : Continuous (fun η : ℝ => 16*c+8*η) := by fun_prop
  have q : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η ≤ 1 ∧ 16*c+8*η ≤ 1/4 ∧
      loss l η (16*c+8*η) ≤ 1/4 := by
    have b : 16*c+8*0 < 1/4 := by simpa using p
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
      mem_nhdsWithin_of_mem_nhds ((g.tendsto 0).eventually (gt_mem_nhds b)),
      mem_nhdsWithin_of_mem_nhds ((f.tendsto 0).eventually (gt_mem_nhds m))]
      with η a h i j using ⟨a,h.le,i.le,j.le⟩
  obtain ⟨η,a,b,d,t⟩ := q.exists
  refine ⟨η,16*c+8*η,η,a,b,by positivity,d,by linarith,a,?_⟩
  intro r u
  refine le_trans ?_ t
  unfold loss
  gcongr

theorem sufficient {C₀ : ℝ} (n : 0 ≤ C₀) (a : 64*C₀ < l.val)
    (b : 4*(16*C₀)^5 < l.val) : Strict l (C₀/l.val) := by
  have p : (0:ℝ) < l.val := by positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ p]
    linarith
  rw [show (l.val:ℝ)^4*(16*(C₀/l.val))^5 = (16*C₀)^5/l.val by field_simp,div_lt_iff₀ p]
  linarith

theorem unbounded (C₀ : ℝ) (n : 0 ≤ C₀) :
    ∃ L : ℝ, ∀ l : ℕ+, L < l.val → Strict l (C₀/l.val) :=
  ⟨max (64*C₀) (4*(16*C₀)^5),fun _ h => sufficient n (max_lt_iff.mp h).1 (max_lt_iff.mp h).2⟩

theorem cut (d : r ≤ α) (y : Smooth l τ α c) : Smooth l τ r c := by
  intro n M β C A s B
  obtain ⟨P,S,w⟩ := y s B
  refine ⟨P,S,w.corner,?_,w.identity⟩
  intro i k
  refine le_trans ?_ (w.row i k)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right d dist_nonneg)) (abs_nonneg _)

end Criterion
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
