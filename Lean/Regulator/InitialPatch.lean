import HistoryEarned
import ThreeLogDisk
import PhysicalAnalytic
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
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {s₁ s₂ : Scale l m H} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}

open Comparison MeasureTheory YMCS.Vertices
variable {W₀ : Comparison.Window l M} {T : Parameters}
  {μ ν θ d₀ q₀ ξ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (rep : ReadsCenter B t Y) (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)


open Forest (component)
theorem start_patch (gate : Gate t) (k : ℤ) :
    ∃ d, 0 < d ∧ ∀ {M : Shape} {β : ℝ} {s : ℝ}, s ≤ d →
      PatchLive (density (N := M) β k) t s := by
  obtain ⟨w,g⟩ := start_disk k
  have p := gate.pos
  have b := w.pos
  refine ⟨min 1 (w.ρ/t),lt_min one_pos (by positivity),?_⟩
  intro N β s h
  obtain ⟨c,F,_,inc⟩ := g N β .signed
  have f (u : AngleSlot N → ℝ) (a : ‖u‖ < s) :
      density β k (expPoint t u) ≠ 0 ∧
      ContDiffAt ℝ ω (fun v => density β k (expPoint t v)) u := by
    obtain ⟨e,r⟩ := lt_min_iff.mp (a.trans_le h)
    have q : ‖angleInput t u‖ < w.ρ := by
      apply (field_box b).mpr
      intro i j
      change |t * enter t u (i,j)| < _
      rw [abs_mul,abs_of_pos p,← Real.norm_eq_abs,mul_comm]
      exact (lt_div_iff₀ p).mp ((norm_le_pi_norm _ _).trans_lt ((gate.inside e.le).trans_lt r))
    have aa : FieldAt (Vacuum.lift (M := N)) (angleInput t u) := by
      exact at_lift contDiffAt_id
    have d₁ := density_analytic inc b _ q (Germ.cx (contDiffAt_const.mul aa.action))
    have y : Vacuum.lift (angleInput t u) = expPoint t u := gate.reads (unit_box e.le)
    refine ⟨by rw [← y]; exact d₁.1,?_⟩
    apply (d₁.2.comp u (chart_at (gate.regular e))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds e)] with v hv
    exact congrArg (density β k) (gate.reads (unit_box hv.le)).symm
  exact ⟨fun u a => (f u a).2,fun u a => (f u a).1⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
