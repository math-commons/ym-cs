import PreviousDensity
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}

namespace Realization

def carried (V : SeriesMat l M) (d z ρ : ℝ) (G : Dens (fine l M)) (i : Site (fine l M)) :=
  subst (sourceSite l M G i) (j.previous V d z ρ)

include p a f h pr room
theorem carried_bound (hl : 2 ≤ l.val) (k : pays hm K G)
    (le : ν ≤ P.α) (le₀ : ν ≤ μ) (i : Site (fine l M)) :
    cost (w (marks l M) hn {scaledSite l i}) (j.carried V d z ρ G i) ≤ K := by
  have e := AbsoluteComposition.move (marks l M) hn (marks l M) (add_nonneg hm hm)
    {scaledSite l i} id (sourceSite l M G i) (j.previous V d z ρ)
    (fun _ _ => mul_le_mul_of_nonneg_right (le₀.trans (le_add_of_nonneg_right hm))
      dist_nonneg) (fun i => (lower_price _ hn P.ha.le le _ _).trans
        (j.previous_price p a f h pr room i))
  rw [Set.image_id] at e
  exact e.trans (site_cost hl k i)

def carriedPoint (E : Branch l M β τ A) (s : Layer t) (y d z ρ : ℝ) (O : Op l M)
    (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  sourcePoint (mixAt E s y d z ρ O u x)

include hu hx ev
theorem carried_read (G : Dens (fine l M)) :
    let v := carriedPoint E s P.y d z ρ O u x
    Propagation.Box v ∧
    lift (atField ρ v) = displace l M (E.center (outputLink s d u)) (jump O z x).ofLp ∧
    YMCS.SeriesGradient.total (j.carried V d z ρ G) (glue u x) =
      YMCS.SeriesGradient.total G v := by
  have b₀ := j.previous_box u x hu hx p a f h O ev pr room
  refine ⟨free_point one_pos le_rfl _ b₀,
    (source_angle _).trans (j.previous_link u x hu hx p a f h O ev pr),
    Eq.trans ?_ (site_read G _ b₀)⟩
  refine sum_congr rfl fun i _ => apply_rows ?_ (glue_box u x hu hx) b₀
    (j.previous_read u x hu hx p a f h O ev) _
  exact ImplicitRows.row_norm _ _ _ _ (j.previous_price p a f h pr room)
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
