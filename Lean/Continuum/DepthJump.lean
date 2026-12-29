import DepthNested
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

def shiftPoint (t z : ℝ) (s : Transition l τ M) (w : Args l M) :=
  (w.1,injection (inverseRootAt t s w.1).toLinearMap z w.2)

def rawPath (t z : ℝ) (s : Transition l τ M) :=
  moved t s ∘ shiftPoint t z s

def noShift (l : ℕ+) (M : Shape) (w : Args l M) := (w.1,(0 : Space2 l M))

lemma shift_zero (t z : ℝ) (s : Transition l τ M) : shiftPoint t z s 0 = 0 := by
  simp only [shiftPoint,Prod.fst_zero,Prod.snd_zero,injection_zero]; rfl

lemma raw_zero_at (t z : ℝ) (s : Transition l τ M) : rawPath t z s 0 = 0 := by
  rw [rawPath,Function.comp_apply,shift_zero,moved_zero]

lemma shift_together (gate : Gate t) (ht : 0 < τ)
    (h : YMCS.Variation.Depth.Together (fun i => off t (r i)) (fun i => off t (s i))) (z : ℝ) :
    YMCS.Variation.Depth.Together (fun i => shiftPoint t z (r i)) (fun i => shiftPoint t z (s i)) := by
  have g := (whiten_together gate ht h).pre (contDiffAt_fst (p := (0 : Args l M))) rfl
  have v : ContDiffAt ℝ ω (fun w : Args l M => vector w.2) 0 :=
    vector_at contDiffAt_snd
  have d := (g.prod (YMCS.Variation.Depth.Together.same v)).post (f := fun q => z • q.1 q.2)
    ((contDiff_const (c := z)).smul (contDiff_fst.clm_apply contDiff_snd))
  exact (YMCS.Variation.Depth.Together.same contDiffAt_fst).prod d

lemma raw_together (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) (z : ℝ) :
    YMCS.Variation.Depth.Together (fun i => rawPath t z (r i)) (fun i => rawPath t z (s i)) :=
  (moved_together gate ht h a b).comp (shift_together gate ht (off_together gate ht h a b) z)
    (fun _ => shift_zero _ _ _) (fun _ => shift_zero _ _ _)

def highAngles (t : ℝ) (x : Space2 l M) :=
  leave t (fineInput l M (0,x))

lemma high_angles_zero (t : ℝ) (l : ℕ+) (M : Shape) :
    highAngles t (0 : Space2 l M) = 0 := by
  change leave t (fineInput l M 0) = 0
  rw [map_zero,leave_zero]

lemma high_angles_reg (t : ℝ) (l : ℕ+) (M : Shape) :
    ContDiffAt ℝ ω (highAngles (l := l) (M := M) t) 0 := by
  let k := (fineInput l M).comp (ContinuousLinearMap.inr ℝ _ _)
  exact ContDiffAt.comp (g := leave t) (f := k) 0 (by rw [map_zero]; exact leave_reg _ _)
    k.contDiff.contDiffAt

lemma high_angles_read (gate : Gate t) (l : ℕ+) (M : Shape) :
    ∀ᶠ x : Space2 l M in 𝓝 0, Link.angular (t/2) (rawPoint x) = highAngles t x := by
  let j := (fineInput l M).comp (ContinuousLinearMap.inr ℝ _ _)
  have a : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [map_zero] using j.continuous.tendsto 0
  exact a.eventually (leave_germ _ gate.pos)

def phaseAt (t z : ℝ) (s : Transition l τ M) (w : Args l M) :=
  highAngles t (rawPath t z s w)

lemma phase_zero (t z : ℝ) (s : Transition l τ M) :
    phaseAt t z s 0 = 0 := by rw [phaseAt,raw_zero_at,high_angles_zero]

lemma phase_together (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) (z : ℝ) :
    YMCS.Variation.Depth.Together (fun i => phaseAt t z (r i)) (fun i => phaseAt t z (s i)) :=
  (raw_together gate ht h a b z).postBase (fun _ => raw_zero_at _ _ _) (fun _ => raw_zero_at _ _ _)
    (high_angles_reg t l M)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
