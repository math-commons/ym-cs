import TripleUpdate
import DepthRule

/-! Strengthening of TripleUpdate from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

include geo ht hl upper ds ang lo eq rate dr budget grid p in
theorem trial_update
    (first : v.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n)
    (last : w.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t (n+1))
    (cp : Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ v w U U')
    (cut : T₁.δ = cuts n) (limit : T₁.δ ≤ y)
    (temp : T₁.t = temperature w)
    (ready : TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) T₁) :
    ∃ (g : LawIndex → Rule v w) (f : ℝ), 0 < f ∧
      (∀ i, Supplies s₂.disk.data.pos (t/2) T₀ (addAll s₁ r θ C₁ k) U' (g i)) ∧
      SmallStep s₂.disk.data.pos t T₀ (TwoFields.Coarse.highPrice l T₁.u * T₁.t^2) U' g ∧
      Axial.Rate l s₂.disk.data.pos t (addAll s₁ r θ C₁ k) T₀ (fixedAll s₁ k R K + T₀)
        T₁.δ T₁.u v.coupling w.coupling U' g ∧
      Together s₁ s₂ R K t b d₀ τ cuts k n (addAll s₁ r θ C₁ k) T₀ U' g f ∧
      TrialStep s₁ s₂ R K t τ (addAll s₁ r θ C₁ k) T₀ T₁.δ (TwoFields.Coarse.highPrice l T₁.u)
        k n U' g := by
  obtain ⟨_,o⟩ := Coupled.stationary h ht cp ds ang lo rate
  cases o with
  | @hessian M β C A G Y B step H u N V η W L F ce pos feed z =>
    obtain ⟨old,_⟩ := Route.ends _ _ first
    have pay (j : ℤ) : ∃ X, Eligible s₂.disk.data.pos t (term s₁ C₁ j) X ∧ Desired B t j X := by
      obtain ⟨X,a,e⟩ := Retained.stationary B h u old j s₁ ds ang ht dr budget ce.point ce.price
      obtain ⟨Z,v,f⟩ := Retained.join B s₁.disk.data.pos j X a e (grid j)
      exact ⟨Z,⟨slower_price s₁.disk.data.pos Z v.1 _ eq.le,v.2⟩,f⟩
    have cost := below (fun i => fixed s₁ (leftLevel k i) (rightLevel k i) R K)
    obtain ⟨g,a,b⟩ := trial_rule geo ht upper cut limit temp ready hl p old first last ce.point
      ce.spectrum pos feed z.2.2.2.2 eq cost (triple_price ⟨z.1,z.2.1⟩ pay k)
    exact ⟨g,_,common_positive _ _ _ _ upper,a,b⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
