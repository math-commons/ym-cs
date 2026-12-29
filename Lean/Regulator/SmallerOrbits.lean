import DensityOnPatch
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


variable {a : ℝ} {I' J' : Laws v.grid} {T' : Profile v.grid}

theorem Move.lower (o : Move s₁ s₂ R K t b ε δ B E W₀)
    (e : 0 < ε) (p : 0 < a) (f : a ≤ b) (g : δ ≤ a * scaleHigh s₂) :
    Move s₁ s₂ R K t a ε δ B E W₀ := by
  obtain ⟨q,d,m,H,r,D,Q,r₁,h,Y,Z,V,L,S,μ,Λ,ν,θ,pr,c,gate,w,k,_,rep,spec,pos,feed,u⟩ :=
    o.data
  have s := f.trans_lt k
  refine ⟨⟨fun v n => o.returns.forms v (n.trans f),?_,?_⟩,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,c,gate,w,s,g,rep,spec,pos,feed,u⟩
  · intro v n
    exact stays_low gate w c s n rep u
  intro v n W
  exact ⟨(o.returns.cut v (n.trans f) W).1,
    fun _ i => stays_high gate w c pr spec s n rep u pos W (positive_high s₂) e p g i⟩

theorem OrbitRun.lower (o : OrbitRun s₁ s₂ R K t b τ cuts N β₀ k n v I' J' T')
    (p : 0 < a) (f : a ≤ b) (g : ∀ i < n, cuts i ≤ a * scaleHigh s₂) :
    ∃ T, OrbitRun s₁ s₂ R K t a τ cuts N β₀ k n v I' J' T := by
  induction o with
  | start _ j k => exact ⟨_,.start _ j k⟩
  | next _ e z w h c ih =>
    obtain ⟨T,v⟩ := ih (fun i u => g i (Nat.lt_succ_of_lt u))
    exact ⟨_,.next v e z w h (c.lower e p f (g _ (Nat.lt_succ_self _)))⟩


theorem RecordedRun.lower {test : RecordTest} (o : RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k n v I' J' T')
    (p : 0 < a) (f : a ≤ b) (g : ∀ i < n, cuts i ≤ a * scaleHigh s₂) :
    ∃ T, RecordedRun test s₁ s₂ R K t a τ cuts N β₀ k n v I' J' T := by
  induction o with
  | start _ j k tag => exact ⟨_,.start _ j k tag⟩
  | next _ e z w h c tag ih =>
    obtain ⟨T,v⟩ := ih (fun i u => g i (Nat.lt_succ_of_lt u))
    exact ⟨_,.next v e z w h (c.lower e p f (g _ (Nat.lt_succ_self _))) tag⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
