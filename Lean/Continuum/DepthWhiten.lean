import DepthRootRegular
import DepthVertical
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

open YMCS.HighForm.Depth
lemma curvature_floor (gate : Gate t) (l : ℕ+) (ht : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : Shape} (s : Transition l τ M), ContDiffAt ℝ ω (off t s) 0 →
      ((curvature t s 0).toLinearMap.IsSymmetric ∧
        ∀ x, c*‖x‖^2 ≤ inner ℝ (curvature t s 0 x) x) := by
  obtain ⟨m,K,hm,_,b⟩ := normal_bounds l ht
  refine ⟨m,hm,?_⟩
  intro M s d
  have e := (curvature_read gate ht s d).self_of_nhds
  rw [coarse_zero] at e
  obtain ⟨o,r,ha,_⟩ := data (Inputs.solved s.old.live)
  refine ⟨e.symm ▸ Stationary.symmetric (regular_physical s.B r o ht ha),?_⟩
  intro x
  change m*‖x‖^2 ≤ inner ℝ ((curvature t s 0).toLinearMap x) x
  rw [e,Stationary.pairing]
  exact (b r o ha s.B x).1

lemma curvature_good (gate : Gate t) (ht : 0 < τ) (s : Transition l τ M)
    (d : ContDiffAt ℝ ω (off t s) 0) : YMCS.HighForm.Depth.Good (curvature t s 0) := by
  obtain ⟨c,h,p⟩ := curvature_floor gate l ht
  obtain ⟨e,b⟩ := p s d
  exact ⟨e,fun x hx => (mul_pos h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).trans_le (b x)⟩

lemma curvature_limit (gate : Gate t) (ht : 0 < τ)
    {A : Space2 l M →L[ℝ] Space2 l M}
    (d : SmoothAtZero (fun i => off t (r i)))
    (h : Tendsto (fun i => curvature t (r i) 0) atTop (𝓝 A)) :
    YMCS.HighForm.Depth.Good A := by
  obtain ⟨c,p,b⟩ := curvature_floor gate l ht
  have q (x) : Tendsto (fun i => curvature t (r i) 0 x) atTop (𝓝 (A x)) :=
    ((ContinuousLinearMap.apply ℝ (Space2 l M) x).continuous.tendsto A).comp h
  refine ⟨fun x y => ?_,fun x hx => ?_⟩
  · exact tendsto_nhds_unique (( (q x).inner tendsto_const_nhds).congr
      (fun i => (b (r i) (d i)).1 x y)) (tendsto_const_nhds.inner (q y))
  exact (mul_pos p (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).trans_le
    (ge_of_tendsto ((q x).inner tendsto_const_nhds)
      (Eventually.of_forall fun i => (b (r i) (d i)).2 x))

def inverseRootAt (t : ℝ) (s : Transition l τ M) := YMCS.HighForm.Depth.whiten ∘ curvature t s

lemma whiten_together (gate : Gate t) (ht : 0 < τ)
    (h : YMCS.Variation.Depth.Together (fun i => off t (r i)) (fun i => off t (s i))) :
    YMCS.Variation.Depth.Together (fun i => inverseRootAt t (r i)) (fun i => inverseRootAt t (s i)) := by
  obtain ⟨A,a,b⟩ := (h.normal.jets 1).base (by simp)
  have k := curvature_limit (r := r) gate ht h.fst a
  exact h.normal.postAt a b (whiten_reg k)
    (fun i => whiten_reg (curvature_good gate ht _ (h.fst i)))
    (fun i => whiten_reg (curvature_good gate ht _ (h.snd i)))

lemma whiten_eq (gate : Gate t) (ht : 0 < τ) (s : Transition l τ M)
    (d : ContDiffAt ℝ ω (off t s) 0) :
    ∀ᶠ u : Vars M in 𝓝 0, ∀ W : Form (leftAction s.B (coarseAt t u)),
      (inverseRootAt t s u).toLinearMap = YMCS.HighForm.root W.symm := by
  filter_upwards [op_read gate ht s d] with u a W
  have w : YMCS.HighForm.Depth.Good (curvature t s u) :=
    ⟨by rw [a W]; exact W.symm,by rw [a W]; exact W.positive⟩
  rw [inverseRootAt,Function.comp_apply,whiten_value w]
  change YMCS.HighForm.root w.symm = YMCS.HighForm.root W.symm
  congr 1
  exact a W

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
