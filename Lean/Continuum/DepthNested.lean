import DepthDeterministic
import Mathlib.Analysis.Analytic.Uniqueness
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

lemma join_germ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E × F → ℂ}
    (a : ContDiffAt ℝ ω f 0) (b : ContDiffAt ℝ ω g 0)
    (e : ∀ᶠ x in 𝓝 (0:E), ∀ᶠ y in 𝓝 (0:F), f (x,y) = g (x,y)) :
    f =ᶠ[𝓝 0] g := by
  have k : {p | ContDiffAt ℝ ω f p ∧ ContDiffAt ℝ ω g p} ∈ 𝓝 ((0:E),(0:F)) :=
    (a.eventually (by simp)).and (b.eventually (by simp))
  obtain ⟨u,i,v,j,r⟩ := mem_nhds_prod_iff.mp k
  obtain ⟨t,p,l⟩ := Metric.mem_nhds_iff.mp j
  have h := (show Tendsto (@Prod.fst E F) (𝓝 0) (𝓝 0) from continuous_fst.tendsto _)
  have q := (show Tendsto (@Prod.snd E F) (𝓝 0) (𝓝 0) from continuous_snd.tendsto _)
  filter_upwards [h.eventually e,h i,q (ball_mem_nhds _ p)] with z a c d
  have f₀ : AnalyticOnNhd ℝ (fun y => f (z.1,y)) (ball (0:F) t) :=
    fun y hy => ((r (a := (z.1,y)) ⟨c,l hy⟩).1.comp (f := fun y => (z.1,y))
      y (contDiffAt_const.prodMk contDiffAt_id)).analyticAt
  have g₀ : AnalyticOnNhd ℝ (fun y => g (z.1,y)) (ball (0:F) t) :=
    fun y hy => ((r (a := (z.1,y)) ⟨c,l hy⟩).2.comp (f := fun y => (z.1,y))
      y (contDiffAt_const.prodMk contDiffAt_id)).analyticAt
  exact f₀.eqOn_of_preconnected_of_eventuallyEq g₀ (convex_ball _ _).isPreconnected
    (mem_ball_self p) a d

abbrev Args (l : ℕ+) (M : Shape) := Vars M × (Slot l M → ℝ)

def inputSplit (w : MixIndex l M → ℝ) : Args l M :=
  (fun i => w (.inr i),fun i => w (.inl i))

lemma split_at (l : ℕ+) (M : Shape) :
    ContDiffAt ℝ ω (inputSplit (l := l) (M := M)) 0 :=
  ContDiffAt.prodMk (contDiffAt_pi.mpr fun _ => contDiffAt_apply ℝ ℝ _ _)
    (contDiffAt_pi.mpr fun _ => contDiffAt_apply ℝ ℝ _ _)

lemma split_join (w : MixIndex l M → ℝ) : Sum.elim (inputSplit w).2 (inputSplit w).1 = w := by
  funext i; cases i <;> rfl

def actualSource (a : Complete z) (w : Args l M) :=
  Complex.exp (evaluateReal a.exponent (Sum.elim w.2 w.1))

lemma actual_reg (a : Complete z) : ContDiffAt ℝ ω (actualSource a) 0 := by
  have d : ContDiffAt ℝ ω (fun w : Args l M => Sum.elim w.2 w.1) 0 :=
    joint_at contDiffAt_fst contDiffAt_snd
  have e : Sum.elim (0 : Slot l M → ℝ) (0 : Vars M) = (0 : MixIndex l M → ℝ) := by
    funext i; cases i <;> rfl
  exact ((analytic_eval a.exponent (u := Sum.elim (0 : Slot l M → ℝ) (0 : Vars M))
    (by rw [e]; simp)).comp (f := fun w : Args l M => Sum.elim w.2 w.1) 0 d).cexp

lemma source_jets (h : YMCS.Variation.Depth.Together (fun i => actualSource (a₁ i)) (fun i => actualSource (a₂ i))) :
    atSourceJets a₁ a₂ := by
  have j := h.pre (split_at l M) rfl
  have k := j.logarithm (u := fun i => evaluateReal (a₁ i).exponent)
    (v := fun i => evaluateReal (a₂ i).exponent)
    (fun i => analytic_eval _ (by simp)) (fun i => analytic_eval _ (by simp))
    (fun i => source_vanish (a₁ i).priced _) (fun i => source_vanish (a₂ i).priced _)
    (fun i => Eventually.of_forall fun x => by simp only [Function.comp_apply,actualSource,split_join])
    (fun i => Eventually.of_forall fun x => by simp only [Function.comp_apply,actualSource,split_join])
  exact k.jets

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
