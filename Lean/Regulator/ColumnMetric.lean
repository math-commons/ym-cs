import LinkCost
/-! A uniformly summable majorant for one differentiated last-link
column, with the fine sites measured in coarse units. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation

open Real
variable {r : ℝ}

lemma coarse_distance (l : ℕ+) (e c : AngleSlot M) :
    dist (rawMark l M e) (rawMark l M c) = dist (locate e.1.1) (locate c.1.1) := by
  unfold rawMark Slice.corner scaledSite Scaled
  rw [one_div]
  exact (Ward.Path.isometry l M).dist_eq (locate e.1.1) (locate c.1.1)

lemma free_from_site (hr : 0 < r) (x : Site (fine l M)) :
    ∑ j, exp (-r * dist (scaledSite (M := M) l x) (anchor l M j)) ≤ highShell l r := by
  let f (j : Free l M) := (j.val.2,YMCS.Ward.Path.offset x j.val.1)
  have a : Function.Injective f := by
    intro i j e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (WilsonFree.offset_inj _ q) p)
  let d (j : Free l M) := dist (locate x) (locate j.val.1)
  have h := RootCount.shells (μ := r*(1/l.val)) (c := 0) (by positivity) d f a (by
    intro j s
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  rw [anchor,scaledSite,scaledSite,Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

def multiplicity (l : ℕ+) (r : ℝ) := 3 * highShell l r

lemma column_total (l : ℕ+) (hr : 0 < r) (e : AngleSlot M) :
    ∑ i : Slot l M, rateAt l r e (.inl i) ≤ multiplicity l r := by
  have h := free_from_site (M := M) hr (start l e.1.1)
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => highShell l r) (fun _ _ => h)) ?_
  simp [Axis,multiplicity]

lemma local_low (hr : 0 < r) (e c : AngleSlot M) :
    rateAt l (r+r) e (.inr c) ≤ rateAt l r e (.inr c) := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

lemma to_span (l : ℕ+) (hr : 0 < r) (e c : AngleSlot M) :
    rateAt l r e (.inr c) ≤ exp (-r * span c e) := by
  change exp (-r * dist (rawMark l M e) (rawMark l M c)) ≤ _
  rw [coarse_distance]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (span_distance e c) (neg_nonpos.mpr hr.le))

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
