import MovingHaar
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}


def PatchAnalytic {N : Shape} (J : Field N → ℂ) (t d : ℝ) :=
  ∀ u, ‖u‖ < d → ContDiffAt ℝ ω (fun v => J (expPoint t v)) u

theorem pushed_at (a : Preserves Y V L t z) (k : d < 1)
    (e : Slice.Admitted J) (j : PatchAnalytic J t d)
    (u : ContDiffAt ℝ ω f p) (v : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < d) (w : ‖g p‖ < d) :
    ContDiffAt ℝ ω (fun i => J (pushedField Y V t z (f i) (g i))) p := by
  have m := (a _ _ (h.trans k) (w.trans k)).1.trans_lt (max_lt h w)
  have n := (joint_norm _ _).trans_lt ((max_lt h w).trans k)
  have s := (realRead_at L n).comp p (joint_at u v)
  apply ((j _ m).comp p s).congr_of_eventuallyEq
  filter_upwards [u.continuousAt.norm.eventually (gt_mem_nhds (h.trans k)),
    v.continuousAt.norm.eventually (gt_mem_nhds (w.trans k))] with i hi wi
  obtain ⟨r,hr⟩ := (a (f i) (g i) hi wi).2
  change _ = J (representative L t (f i) (g i))
  rw [hr,e.inv]

theorem pushed_distance (a : Preserves Y V L t z) (gate : Gate t) (j : GoodKernel l q)
    (c : Covers t q d) (u : ContDiffAt ℝ ω f p) (v : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < d) (w : ‖g p‖ < d) :
    ContDiffAt ℝ ω (fun i =>
      distance l M (pushedField Y V t z (f i) (g i)) (expPoint t (f i))) p := by
  obtain ⟨m,r,hr⟩ := a _ _ (h.trans c.2.1) (w.trans c.2.1)
  refine regular_distance j (transport_at gate u v (h.trans c.2.1))
    (Colour.angle_field (chart_at (t := t/2) u)) r ?_
  rw [← hr]
  exact c.2.2 (m.trans_lt (max_lt h w))

end
end YMCS.Torus.Vacuum.Slice.Continuation
