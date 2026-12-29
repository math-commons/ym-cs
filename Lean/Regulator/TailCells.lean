import CellMetric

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

abbrev Lift (l : ℕ+) (M : Shape) :=
  AngleSlot (fine l M) → Series (Letter l M)

abbrev Dens (N : Shape) := Site N → OutputSeries N
abbrev Joint (l : ℕ+) (M : Shape) := Site M → Series (Letter l M)

def pays (hr : 0 ≤ r) (K : ℝ) (F : Dens M) :=
  ∀ x, cost (w (fineMark M) hr {locate x}) (F x) ≤ K

def jointPays (hr : 0 ≤ r) (K : ℝ) (U : Joint l M) :=
  ∀ x, cost (w (marks l M) hr {Slice.corner l M x}) (U x) ≤ K

def accepts (hr : 0 ≤ r) (δ : ℝ) (S : Lift l M) :=
  Rows (rescale l M ∘ fineMark (fine l M)) (marks l M) (add_nonneg hr hr) δ S

def inherited (S : Lift l M) (F : Dens (fine l M)) (x : Site M) :=
  (l.val:ℝ) • ∑ y ∈ univ.filter (fun y => parent l M y = x),
    subst (fromDegree 5 (F y)) S

def loss (l : ℕ+) (r δ : ℝ) := (l.val:ℝ)^4 * Real.exp ((r+r)*3) * δ^5


theorem propagate (hl : 2 ≤ l.val) (z : 0 < δ) (e : δ ≤ 1)
    {F : Dens (fine l M)} {S : Lift l M}
    (s : accepts hr δ S) (k : 0 ≤ K) (f : pays hr K F) :
    jointPays (add_nonneg hr hr) (loss l r δ*K) (inherited S F) := by
  intro x
  let c := univ.filter (fun y => parent l M y = x)
  let u := Real.exp ((r+r)*3) * (δ^5*K)
  have n : 0 ≤ u := by unfold u; positivity
  have m : (c.card:ℝ) ≤ (l.val:ℝ)^3 := by exact_mod_cast cube l x
  rw [inherited,scaleCost,abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((sumCost _ _ _).trans (sum_le_sum (g := fun _ => u) ?_)) (by positivity)) ?_
  · intro y hy
    have g := ClassicalTail.gain (marks l M) (add_nonneg hr hr) (fineMark (fine l M)) hr _ (locate y)
      (short hr hl) (F y) z e s 5
    rw [← (mem_filter.mp hy).2]
    refine (ImplicitRows.shift _ _ _ (scaledSite l y) _).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pin_bound y) (add_nonneg hr hr)))
      (g.trans (mul_le_mul_of_nonneg_left (f y) (by positivity))) (SpatialCost.nonneg _ _)
      (Real.exp_pos _).le
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m n) (Nat.cast_nonneg _)).trans_eq ?_
  unfold u loss
  ring

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
