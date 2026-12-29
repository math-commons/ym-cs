import RouteDisk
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


structure CommonCore (l : ℕ+) (τ : ℝ) (h : 0 < r) (ha : 0 < a)
    (D K R D₀ δ J ρ t : ℝ) (s L y m H W q : ℝ) : Prop where
  rate : 0 < s
  cost : 0 ≤ L
  width : 0 < y
  lower : 0 < m
  upper : 0 < H
  pos : 0 < q
  disk : RouteDisk l τ h ha D K R D₀ δ J ρ t rate.le L y
  step : CoreStep l τ rate.le L y m H W q

theorem common_core (h : 0 < r) (ha : 0 < a) (D J : ℝ) (hl : 2 ≤ l.val)
    (ht : 0 < τ) (tune : Tuned R D₀ K ρ δ) (p : 0 < t) :
    ∃ s L y m H W q, CommonCore l τ h ha D K R D₀ δ J ρ t s L y m H W q := by
  obtain ⟨α,m,H,hα,hm,hh,w⟩ := fixed_cores hl ht
  have z := lt_min hα h
  obtain ⟨L,y,k₀,p₀,ad⟩ := route_disk (h := h) (ha := ha) (τ := τ) (D := D)
    (J := J) hl tune p z.le (min_le_right _ _)
  obtain ⟨W,q,pq,f⟩ := w _ z (min_le_left _ _) L y k₀ p₀
  exact ⟨_,_,_,_,_,_,_,z,k₀,p₀,hm,hh,pq,ad,f q pq le_rfl⟩

variable (c : CommonCore l τ h ha D K R D₀ δ J ρ t s L y m H W q)

include c
theorem fixed_pairs (z : Route l τ h ha D K R D₀ δ J ρ t n N β C₀ A₀ F₀) :
    Matches (candidate n t β A₀ F₀) q := by
  induction z with
  | first =>
    exact fun V g _ _ => congrArg (_ * ·) (energy_rotated g V)
  | next prev B₁ j old price ih =>
    obtain ⟨_,e⟩ := c.step prev.ends.1 B₁ (c.disk prev)
      (c.disk (.next prev B₁ j old price)) ih
    exact e.pairs

theorem fixed_center (z : Route l τ h ha D K R D₀ δ J ρ t n (fine l M) β C A G)
    (w : Route l τ h ha D K R D₀ δ J ρ t (n+1) M (β/l.val) (Schur.step l M τ C)
      B.output F) :
    ∃ E, AtCore B (candidate n t β A G) (candidate (n+1) t (β/l.val) B.output F)
      E q m H (s/4) W :=
  c.step z.ends.1 B (c.disk z) (c.disk w) (fixed_pairs c z)

end
end YMCS.Torus.Vacuum.Slice.Continuation
