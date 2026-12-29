import ClassicalRepresentative
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


variable {u v a : ℝ}

variable {D₀ R δ J : ℝ} {h : 0 < r} {ha : 0 < a} {G : Dens (fine l M)}
  {F : Dens M}

open Propagation.Assembly
variable {N : Shape} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N}
  {n : ℕ} {s L m H W : ℝ} {hs : 0 ≤ s}


def candidate (n : ℕ) (t β : ℝ) (A₀ : Field N → ℝ) (F₀ : Dens N) : Field N → ℝ :=
  if n = 0 then A₀ else actionAt F₀ t β

def RouteDisk (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J ρ t : ℝ) (hs : 0 ≤ s) (L y : ℝ) :=
  ∀ {N : Shape} {β : ℝ} {C : Schur.Cov N} {A : Field N → ℝ} {F : Dens N} {n},
    Route l τ h ha D K R D₀ δ J ρ t n N β C A F →
    Proxy hs L y β A (candidate n t β A F)

theorem route_disk (hl : 2 ≤ l.val) (tune : Tuned R D₀ K ρ δ) (p : 0 < t)
    (hs : 0 ≤ s) (e : s ≤ r) : ∃ L y, 0 ≤ L ∧ 0 < y ∧
      RouteDisk l τ h ha D K R D₀ δ J ρ t hs L y := by
  obtain ⟨w,o⟩ := initial l τ hs
  let L := max w.K (t^2 * priceAt K R ρ)
  let y := min w.y t
  have py : 0 < y := lt_min w.analytic p
  refine ⟨L,y,le_max_of_le_left w.cost,py,?_⟩
  intro N β C A F n b
  cases b with
  | @first M β k V _ =>
    exact ⟨weaker_paid (le_refl s) (le_max_left _ _)
      (resize (o _ _ k).disk py (min_le_left _ _)),Filter.EventuallyEq.rfl⟩
  | next path B₁ z old v₀ =>
    have k := (Schur.history (tower_properties (data old).2.1).1).1
    have cost := full_cost hl tune path.ends.2 z
    have d := action_paid p k cost
    rw [candidate,if_neg (Nat.succ_ne_zero _)]
    exact ⟨weaker_paid e (le_max_right _ _) (resize d py (min_le_right _ _)),
      action_agrees p k v₀.1⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
