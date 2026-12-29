import DepthRaw
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

variable {β : ℝ} {V₀ : Field (fine l M) → ℝ}
    {u v : ℕ → Sample p M p.T} {z : Sample p M p.T}
    {a₁ : ∀ i, Complete (u i)} {a₂ : ∀ i, Complete (v i)}

def ReadsRaw (t ρ : ℝ) (s : Transition l τ M) (u : Vars M) (x : Slot l M → ℝ) :=
  let w : Args l M := (u,x)
  let y := (shiftPoint t ρ s w).2
  let a := coarseAt t u
  leftAction s.B a y = off t s (shiftPoint t ρ s w) ∧
    Slice.displace l M (s.B.center (Vacuum.lift a)) y.ofLp = rawPoint (rawPath t ρ s w) ∧
    angleAt s.B t (enter t u) y = phaseAt t ρ s w ∧ Propagation.Box (phaseAt t ρ s w)

lemma read_pair_germ (gate : Gate t) (s : Transition l τ M) (ρ : ℝ) :
    ∀ᶠ u : Vars M in 𝓝 0, ∀ᶠ x : Slot l M → ℝ in 𝓝 0, ReadsRaw t ρ s u x := by
  have k := coarse_small gate M
  have b : Tendsto (highAt t s) (𝓝 0) (𝓝 0) := (selected_limit s.B).comp k
  have r := (raw_tends.comp b).eventually raw_recover.eventually_nhds
  have g : Tendsto (highAngles (l := l) (M := M) t) (𝓝 0) (𝓝 0) := by
    simpa only [high_angles_zero] using (high_angles_reg t l M).continuousAt.tendsto
  have p := b.eventually ((high_angles_read gate l M).and (g.eventually Propagation.boxes)).eventually_nhds
  filter_upwards [r,p,k.eventually (selected_point s.B),left_germ gate s] with u a h c lft
  let o := (inverseRootAt t s u).toLinearMap
  have f := injection_small o ρ
  have j : Tendsto (Moving.turn (highAt t s u)) (𝓝 0) (𝓝 (highAt t s u)) := by
    simpa only [turn_origin] using (smooth_turn (highAt t s u)).continuousAt.tendsto
  filter_upwards [f.eventually lft,(j.comp f).eventually h,
    ((at_displaced (rawPoint (highAt t s u))).comp f).eventually a] with x e d w
  have q : Slice.displace l M (s.B.center (Vacuum.lift (coarseAt t u))) (injection o ρ x).ofLp =
      rawPoint (rawPath t ρ s (u,x)) := by
    rw [← c]
    change _ = rawPoint (Moving.turn (highAt t s u) (injection o ρ x))
    rw [Moving.turn_raw]
    exact (w (raw_tree (raw_tree_point _) _)).symm
  refine ⟨e,q,?_,d.2⟩
  change Link.angular (t/2) (Slice.displace l M (s.B.center (Vacuum.lift (coarseAt t u)))
    (injection o ρ x).ofLp) = _
  rw [q]
  exact d.1

lemma still_reads (s : Transition l τ M) (t ρ : ℝ) (u : Vars M)
    (b : ReadsRaw t ρ s u 0) :
    leftAction s.B (coarseAt t u) 0 = off t s (u,0) ∧
      s.B.center (Vacuum.lift (coarseAt t u)) = rawPoint (rawPath t ρ s (u,0)) := by
  have k := b.1
  have h := b.2.1
  simp only [shiftPoint,injection_zero] at k h
  rw [show (0:Space2 l M).ofLp = 0 from rfl,still] at h
  exact ⟨k,h⟩

lemma wave_read (a : Complete z) {u : Vars M} {x : Slot l M → ℝ}
    (b : ReadsRaw p.t (scaleHigh p.s₂) a.step u 0)
    (c : ReadsRaw p.t (scaleHigh p.s₂) a.step u x) (j : ℤ) :
    physicalFactor (leftAction a.step.B (coarseAt p.t u)) j
      (a.step.B.center (Vacuum.lift (coarseAt p.t u))) a.T.t (scaleHigh p.s₂)
      (inverseRootAt p.t a.step u).toLinearMap x = a.aux j (u,x) := by
  obtain ⟨e,q⟩ := still_reads _ _ _ _ b
  have d := c.1
  have f := c.2.1
  simp only [shiftPoint] at d f
  rw [q] at f
  simp only [physicalFactor,d,f,e,q,Complete.aux,waveFactor,waveEnergy,stillAt,shiftPoint,noShift]

lemma phase_read (a : Complete z) {u : Vars M} {x : Slot l M → ℝ}
    (c : ReadsRaw p.t (scaleHigh p.s₂) a.step u x) :
    sumAt z.x (angleAt a.step.B p.t (enter p.t u)
      (injection (inverseRootAt p.t a.step u).toLinearMap (scaleHigh p.s₂) x)) = a.oldPhase (u,x) := by
  rw [Complete.oldPhase,read_eq _ c.2.2.2,← c.2.2.1]
  rfl

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
