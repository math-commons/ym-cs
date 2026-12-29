import ThreePhysicalInputs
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


def Inscribed (t b q : ℝ) :=
  ∀ {M : Shape} {U : Field M}, Small q U → ∃ u, ‖u‖ ≤ b ∧ U = expPoint t u

open scoped Matrix.Norms.L2Operator in
theorem inscribe (p : 0 < t) (f : 0 < b) :
    ∃ q, 0 < q ∧ Inscribed t b q := by
  obtain ⟨q,y,h⟩ := Angular.uniform_ball (mul_pos f (half_pos p))
  refine ⟨q,y,?_⟩
  intro N U e
  have k : ∀ i, dist (U i) 1 < q := fun i => by rw [← deq]; exact e i
  let u := fun i : AngleSlot N => Angular.angle (U i.1) i.2 / (t/2)
  refine ⟨u,(pi_norm_le_iff_of_nonneg f.le).mpr ?_,?_⟩
  · intro i
    unfold u
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (half_pos p)]
    exact ((div_lt_iff₀ (half_pos p)).mpr ((h _ (k i.1)).2 i.2)).le
  funext i
  have z : atField (t/2) u i = Angular.angle (U i) := by
    ext j
    exact mul_div_cancel₀ (Angular.angle (U i) j) (half_pos p).ne'
  change U i = Angular.put (atField (t/2) u i)
  rw [z,(h _ (k i)).1]

end
end YMCS.Torus.Vacuum.Slice.Continuation
