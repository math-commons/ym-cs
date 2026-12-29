import ClosedDomains
import ExactWindowProfile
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


def orbit (T : Profile M) : Profile M where
  Q := {V | ∃ U, Forest.Lifted T V U}
  val i V := if h : ∃ U, Forest.Lifted T V U then T.val i h.choose else 0

theorem read_orbit {T : Profile M} {J : Laws M} (e : T.exact J) (f : J.Regular) :
    (orbit T).exact J := by
  intro V v i
  change ∃ U, Forest.Lifted T V U at v
  simp only [orbit,dif_pos v]
  exact Forest.Lifted.read v.choose_spec e f i

lemma returns_to {T : Profile M} {U : Field M} (g : patch M t b ⊆ T.Q)
    (e : Reenters t b U) : U ∈ (orbit T).Q := by
  obtain ⟨V,v,w,h⟩ := e
  exact ⟨V,g v,w,h.symm⟩

theorem orbit_integral (c : Returns E W₀ t b ε δ)
    (p : 0 < ε) (a : 0 < δ) (h : 0 ≤ heat τ ε) (g : J.Regular)
    (e : T.exact J) (f : patch (fine l M) t b ⊆ T.Q)
    (k : ‖u‖ ≤ b) (W : CoreForm E t u) (i : LawIndex) :
    component (J.out W₀.cut h) i (expPoint t u) = integrateProfile (orbit T) W ε δ i := by
  obtain ⟨id₀,r₀⟩ := c.cut u k W
  rw [Forest.component_out,Identifies.integral volume id₀ p (div_pos a p)
    (Forest.component_admitted g i),integrateProfile]
  congr 1
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos a p)] with X x
  rw [read_orbit e g _ (returns_to f (r₀ X x)) i]

end
end YMCS.Torus.Vacuum.Slice.Continuation
