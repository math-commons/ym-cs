import OrbitProfile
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


def resultProfile (T : Profile (fine l M)) (c : Returns E W₀ t b ε δ) : Profile M where
  Q := patch M t b
  val i V := if h : ∃ v, ‖v‖ ≤ b ∧ expPoint t v = V then
    integrateProfile (orbit T) (Classical.choice (c.forms h.choose h.choose_spec.1)) ε δ i
    else 0

theorem result_exact (c : Returns E W₀ t b ε δ)
    (p : 0 < ε) (a : 0 < δ) (h : 0 ≤ heat τ ε) (g : J.Regular)
    (e : T.exact J) (f : patch (fine l M) t b ⊆ T.Q) :
    (resultProfile T c).exact (J.out W₀.cut h) := by
  rintro V ⟨v,m₀,rfl⟩ i
  have t₀ : ∃ v₀, ‖v₀‖ ≤ b ∧ expPoint t v₀ = expPoint t v :=
    ⟨v,by simpa using m₀,rfl⟩
  simp only [resultProfile,dif_pos t₀]
  have x := orbit_integral c p a h g e f t₀.choose_spec.1
    (Classical.choice (c.forms t₀.choose t₀.choose_spec.1)) i
  exact (congrArg (component (J.out W₀.cut h) i) t₀.choose_spec.2).symm.trans x

theorem result_value (c : Returns E W₀ t b ε δ)
    (p : 0 < ε) (a : 0 < δ) (h : 0 ≤ heat τ ε) (g : J.Regular)
    (e : T.exact J) (f : patch (fine l M) t b ⊆ T.Q)
    (k : ‖u‖ ≤ b) (W : CoreForm E t u) (i : LawIndex) :
    (resultProfile T c).val i (expPoint t u) = integrateProfile (orbit T) W ε δ i :=
  ((result_exact c p a h g e f) _ ⟨u,by simpa using k,rfl⟩ i).symm.trans
    (orbit_integral c p a h g e f k W i)

end
end YMCS.Torus.Vacuum.Slice.Continuation
