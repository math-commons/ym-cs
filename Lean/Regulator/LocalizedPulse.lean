import ScaleIdentity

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

lemma pulse_box : Box (Pi.single i (1 : ℝ)) := by
  intro j
  by_cases e : j = i <;> simp [e]

lemma zero_away {T : Series (Slot l M)} (g : Starts 1 T) (m : Slot l M →₀ ℕ)
    (a : i ∉ m.support) : SeriesGradient.term T m (Pi.single i 1) = 0 := by
  rw [SeriesGradient.term]
  by_cases z : m = 0
  · rw [z,g _ (by simp [degree_count]),zero_mul]
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show m.support ≠ ∅ from mt Finsupp.support_eq_empty.mp z)
  have q : (⟨j,0⟩ : Σ _ : Slot l M, ℕ) ∈ slots m := by
    simp [slots,hj,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)]
  have e : j ≠ i := fun w => a (w ▸ hj)
  rw [prod_eq_zero q (by simp [e]),mul_zero]

lemma pulse_decay (y : Scaled l M) {T : Series (Slot l M)} (g : Starts 1 T) :
    ‖evaluateReal T (Pi.single i 1)‖ ≤ Real.exp (-r * dist (loc i) y) * cost (w loc h.le {y}) T := by
  have c := sum_terms T _ (pulse_box i)
  have s := (converges (w loc h.le {y}) T).mul_left (Real.exp (-r * dist (loc i) y))
  rw [cost,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm c.norm).trans (c.norm.tsum_le_tsum ?_ s)
  intro m
  by_cases a : i ∈ m.support
  · have b : dist (loc i) y ≤ Metric.diam ({y} ∪ loc '' (m.support : Set (Slot l M))) :=
      Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Or.inr ⟨i,a,rfl⟩) (Or.inl rfl)
    have p : 1 ≤ Real.exp (-r * dist (loc i) y) * (w loc h.le {y}).val m := by
      simp only [w,← Real.exp_add,Real.one_le_exp_iff]
      nlinarith
    rw [SeriesGradient.term,norm_mul,norm_prod,← mul_assoc]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (le_mul_of_one_le_left (norm_nonneg _) p)
    exact prod_le_one (fun _ _ => norm_nonneg _) fun j _ => by simpa using pulse_box i j.1
  rw [zero_away i g m a,norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (SpatialCost.pos (w loc h.le {y}) _) (norm_nonneg _))

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
