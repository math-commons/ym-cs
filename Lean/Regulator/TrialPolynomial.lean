import CostSplit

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

variable (ht : 0 < τ)

variable (N : Lift l M)

def grouped (N : Lift l M) (G : Dens (fine l M)) : Joint l M := fun x =>
  (l.val:ℝ) • ∑ y ∈ univ.filter (fun y => parent l M y = x), subst (G y) N

theorem group_price (hl : 2 ≤ l.val) (s : accepts hr 1 N) (k : 0 ≤ K) (f : pays hr K G) :
    jointPays (add_nonneg hr hr) (loss l r 1*K) (reduced (grouped N G)) := by
  intro x
  have d := dilate_cost (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (w (marks l M) (add_nonneg hr hr) {Slice.corner l M x}) (grouped N G x) 0
  rw [Degrees.whole,pow_zero,one_mul] at d
  refine d.trans ?_
  let c := univ.filter (fun y => parent l M y = x)
  let u := Real.exp ((r+r)*3) * K
  have n : 0 ≤ u := by unfold u; positivity
  have m : (c.card:ℝ) ≤ (l.val:ℝ)^3 := by exact_mod_cast cube l x
  rw [grouped,scaleCost,abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((sumCost _ _ _).trans (sum_le_sum (g := fun _ => u) ?_)) (by positivity)) ?_
  · intro y hy
    have g := ClassicalTail.gain (marks l M) (add_nonneg hr hr) (fineMark (fine l M)) hr _ (locate y)
      (short hr hl) (G y) one_pos le_rfl s 0
    rw [Degrees.whole,pow_zero,one_mul] at g
    rw [← (mem_filter.mp hy).2]
    refine (ImplicitRows.shift _ _ _ (scaledSite l y) _).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pin_bound y) (add_nonneg hr hr)))
      (g.trans (f y)) (SpatialCost.nonneg _ _) (Real.exp_pos _).le
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m n) (Nat.cast_nonneg _)).trans_eq ?_
  unfold u loss
  ring

def reads (N : Lift l M) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
    (v : AngleSlot (fine l M) → ℝ) :=
  ∀ i, evaluateReal (N i) ((1/4:ℝ) • argument u x) = (v i:ℂ)

theorem group_read (s : accepts hr 1 N) (hu : Box u) (hx : Box x)
    (v : AngleSlot (fine l M) → ℝ) (hv : Box v) (g : reads N u x v) :
    SeriesGradient.total (reduced (grouped N G)) (argument u x) =
      (l.val:ℝ) • SeriesGradient.total G v := by
  let w := (1/4:ℝ) • argument u x
  have z := box_arg u x hu hx
  have b : Box w := argument_quarter u x hu hx
  have y (i) : evaluate (unitPoint w b) (N i) = (v i:ℂ) := by
    rw [← eval_eq]; exact g i
  have eq (i) : evaluate (unitPoint w b) (subst (G i) N) = evaluateReal (G i) v := by
    rw [← eval_eq]
    exact apply_rows (row_norm _ _ _ _ s) b hv y _
  simp only [SeriesGradient.total,eval_eq _ _ z]
  rw [reduced_read _ _ z]
  change SeriesGradient.total (grouped N G) w = _
  simp only [SeriesGradient.total,grouped,eval_eq _ _ b,map_smul,map_sum,eq,← smul_sum,sum_fiberwise]

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
