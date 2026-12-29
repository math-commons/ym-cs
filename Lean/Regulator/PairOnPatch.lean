import TriplePatch
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

theorem pair_on_patch {J : Field M → ℂ} {F : YMCS.AnalyticHistory.Family M}
    {A P : Field M → ℝ} {c : ℂ}
    (gate : Gate t) (p : 0 < d₀) (q : d₀ < 1) (v : 0 < y) (e : 0 < β)
    (pr : Proxy hr K y β A P) (a : GermPair A J k j c t F)
    (live : PatchLive J t d₀) (det : PatchLive (detPair (M := M) k j) t d₀)
    (h : ‖u‖ < min d₀ (y/t)) :
    J (expPoint t u) =
      c * Complex.exp (-(P (expPoint t u):ℂ) + sumAt F u) * detPair k j (expPoint t u) := by
  have s := (lt_min_iff.mp h).1.trans q
  rw [sum_read F (unit_box s.le)]
  refine continue_real (u := fun v => J (expPoint t v))
    (v := fun v => c * Complex.exp (-(P (expPoint t v):ℂ) + YMCS.SeriesGradient.total F v) *
      detPair k j (expPoint t v)) (lt_min p (div_pos v gate.pos))
    (fun x hx => live.1 _ (lt_min_iff.mp hx).1) ?_ ?_ h
  · intro x hx
    obtain ⟨b,r⟩ := lt_min_iff.mp hx
    have u₀ := b.trans q
    have z := (analytic_input pr.disk e _ v (enter_small gate v u₀ r)).comp x
      (chart_at (gate.regular u₀))
    have y₀ : ContDiffAt ℝ ω (fun v => (P (expPoint t v):ℂ)) x := by
      apply z.congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds u₀)] with z w
      simp only [Function.comp_apply,angleInput,gate.reads (unit_box w.le)]
    have d := det.1 x b
    exact (contDiffAt_const.mul (y₀.neg.add (regular_total F u₀)).cexp).mul d
  filter_upwards [(exp_tends M t).eventually a,(exp_tends M t).eventually pr.germ,
    angular_inverse gate.pos,Propagation.boxes] with x b e y k
  rw [b,e,y,sum_read F k]

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
